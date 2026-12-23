/-
The left partial trace of dots and crossings in the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.Spanning.Caps
import Canon.Lemmas.KacMoody.Spanning.UpOp

/-!
# The left partial trace

In a 2-category presented with the generators of Khovanov and Lauda whose relations contain
the common relations and those of `KacMoody.extendedRel`, let `f` be an arrow of Rouquier's
category `B` from `E_i E_x` to `E_i E_y`, drawn on upward strands. Closing its first strand on
the left, by a unit `η_i` below and a cap `ε'_i` above, gives a combination of arrows of `B`
from `E_x` to `E_y` with polynomials in the bubbles of colour `i` on their left
(`KacMoody.Spanning.trace_mem_traceSpan`). This is the left partial trace
`KacMoody.Spanning.UnitBase` of the normal forms (`KacMoody.Spanning.unitBase`).

The proof sorts the arrows by the crossings of the first strand
(`KacMoody.mem_headArrows_sup`). With a straight first strand the closure is a bubble with
dots. With one crossing it is a left curl with dots on its loop
(`KacMoody.Spanning.curlOp`); the dots leave the loop through the crossing, and the curl
without dots is a combination of bubbles and dots (`KacMoody.Zunit_Zcross_Zlcounit`).
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} {h : I → X →+ ℤ} {c : X → I → kˣ}

/-- The coefficients of the inverse power series `KacMoody.invSeries` are polynomials in the
coefficients of the series. -/
theorem invSeries_mem_adjoin {B : Type*} [Ring B] [Algebra k B] (c : k) (q : ℕ → B) (n a : ℕ) :
    invSeries k c q n a ∈ Algebra.adjoin k (Set.range q) := by
  induction n generalizing a with
  | zero => exact zero_mem _
  | succ n ih =>
    rw [invSeries_succ]
    by_cases ha : a = n
    · subst ha
      rw [Function.update_self]
      split_ifs with h0
      · exact Subalgebra.algebraMap_mem _ c
      · exact neg_mem (Subalgebra.smul_mem _ (sum_mem fun b _ =>
          mul_mem (ih b) (Algebra.subset_adjoin ⟨_, rfl⟩)) c)
    · rw [Function.update_of_ne ha]
      exact ih a

namespace Spanning

/-- A polynomial in the bubbles of a region commutes with the projection onto the entries at
the word of the region. -/
theorem P_mul_comm_of_mem_adjoin_bubAt (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {D : Module.End k (UFam k α R a)}
    (hD : D ∈ Algebra.adjoin k (bubAt k α R a ur i v)) : P a ur v * D = D * P a ur v := by
  induction hD using Algebra.adjoin_induction with
  | mem B hB =>
    obtain ⟨m, rfl | rfl⟩ := hB
    · ext f : 1
      rw [Module.End.mul_apply, Module.End.mul_apply, ZbubCW_apply, ZbubCW_apply,
        P_Zlunit a _ _ _ _ _ rfl, Zcounit_P a ur ur i v v rfl]
    · ext f : 1
      rw [Module.End.mul_apply, Module.End.mul_apply, ZbubCCW_apply, ZbubCCW_apply,
        P_Zunit a _ _ _ _ _ rfl, Zlcounit_P a ur ur i v v rfl]
  | algebraMap r => exact (Algebra.commutes r _).symm
  | add D D' _ _ ih ih' => rw [mul_add, add_mul, ih, ih']
  | mul D D' _ _ ih ih' => rw [← mul_assoc, ih, mul_assoc, ih', mul_assoc]

/-- A counterclockwise bubble of a given degree, real or fake, followed by an operator
concentrated at the word of its region, is a polynomial in the bubbles of the region followed
by this operator. -/
theorem exists_ZccwBub_mul_eq (a : X) (ur : List (Letter I)) (i : I) (n : ℕ)
    (v : List (Letter I)) {S : Module.End k (UFam k α R a)} (hS : P a ur v * S = S) :
    ∃ D ∈ Algebra.adjoin k (bubAt k α R a ur i v), ZccwBub h c a ur i n v * S = D * S := by
  by_cases hn : 0 ≤ -h i (wordAct (act α) v a) - 1 + n
  · exact ⟨ZbubCCW a ur i _ v, Algebra.subset_adjoin ⟨_, Or.inr rfl⟩, by
      rw [ZccwBub_of_nonneg a ur i n v hn]⟩
  · have hD : invSeries k (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k)
        (fun b => (ZbubCW a ur i (h i (wordAct (act α) v a) - 1 + b).toNat v :
          Module.End k (UFam k α R a))) (n + 1) n ∈
        Algebra.adjoin k (bubAt k α R a ur i v) :=
      Algebra.adjoin_mono (by rintro _ ⟨b, rfl⟩; exact ⟨_, Or.inl rfl⟩)
        (invSeries_mem_adjoin _ _ _ _)
    exact ⟨_, hD, by
      rw [ZccwBub_of_neg a ur i n v (not_le.1 hn), P_mul_comm_of_mem_adjoin_bubAt a ur i v hD,
        mul_assoc, hS]⟩

/-- The normal forms at a word that are stable under the bubbles of colour `i` with dots in a
region are stable under the polynomials in these bubbles. -/
theorem NF.adjoin_bubAt {a : X} {w ur : List (Letter I)} {i : I} {v : List (Letter I)}
    (hbub : ∀ (m : ℕ) (g : UFam k α R a), NF a w g →
      NF a w (ZbubCW a ur i m v g) ∧ NF a w (ZbubCCW a ur i m v g))
    {D : Module.End k (UFam k α R a)} (hD : D ∈ Algebra.adjoin k (bubAt k α R a ur i v))
    {g : UFam k α R a} (hg : NF a w g) : NF a w (D g) := by
  induction hD using Algebra.adjoin_induction generalizing g with
  | mem B hB =>
    obtain ⟨m, rfl | rfl⟩ := hB
    · exact (hbub m g hg).1
    · exact (hbub m g hg).2
  | algebraMap r =>
    rw [Module.algebraMap_end_apply]
    exact NF.smul _ r g hg
  | add D D' _ _ ih ih' =>
    rw [LinearMap.add_apply]
    exact NF.add _ _ _ (ih hg) (ih' hg)
  | mul D D' _ _ ih ih' =>
    rw [Module.End.mul_apply]
    exact ih (ih' hg)

/-- The operator of the left curl on a strand `E_i` between the words `ur.reverse` and `v`,
with `m₂` dots on its loop before the crossing and `m₁` dots after it: the unit `η_i` on the
left of the strand, `m₂` dots on the new strand `E_i`, the crossing `τ_ii`, `m₁` dots on the
first strand, and the cap `ε'_i`. -/
noncomputable def curlOp (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (m₂ m₁ : ℕ) : Module.End k (UFam k α R a) :=
  Zunit a ur i ((1, i) :: v) * Zdot a ((-1, i) :: ur) i ((1, i) :: v) ^ m₂ *
    Zcross a ((-1, i) :: ur) i i v * Zdot a ((-1, i) :: ur) i ((1, i) :: v) ^ m₁ *
    Zlcounit a ur i ((1, i) :: v)

/-- The operator of a left curl with dots, applied to a family. -/
theorem curlOp_apply (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) (m₂ m₁ : ℕ)
    (f : UFam k α R a) :
    curlOp a ur i v m₂ m₁ f =
      Zunit a ur i ((1, i) :: v) ((Zdot a ((-1, i) :: ur) i ((1, i) :: v) ^ m₂)
        (Zcross a ((-1, i) :: ur) i i v ((Zdot a ((-1, i) :: ur) i ((1, i) :: v) ^ m₁)
          (Zlcounit a ur i ((1, i) :: v) f)))) :=
  rfl

variable (h c) in
/-- The span of the operators of a counterclockwise bubble of colour `i`, of a given degree or
with a given number of dots, on the left of a strand `E_i` between the words `ur.reverse` and
`v`, after dots on the strand. -/
def curlSpan (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) :
    Submodule k (Module.End k (UFam k α R a)) :=
  Submodule.span k
    ({Ψ | ∃ g t : ℕ, Ψ = ZccwBub h c a ur i g ((1, i) :: v) * Zdot a ur i v ^ t} ∪
      {Ψ | ∃ m t : ℕ, Ψ = ZbubCCW a ur i m ((1, i) :: v) * Zdot a ur i v ^ t})

/-- The span `KacMoody.Spanning.curlSpan` is stable under a further dot on the strand, after
the bubble. -/
theorem mul_Zdot_mem_curlSpan {a : X} {ur : List (Letter I)} {i : I} {v : List (Letter I)}
    {Ψ : Module.End k (UFam k α R a)} (hΨ : Ψ ∈ curlSpan h c a ur i v) :
    Ψ * Zdot a ur i v ∈ curlSpan h c a ur i v := by
  induction hΨ using Submodule.span_induction with
  | mem Ψ hΨ =>
    rcases hΨ with ⟨g, t, rfl⟩ | ⟨m, t, rfl⟩
    · rw [mul_assoc, ← pow_succ]
      exact Submodule.subset_span (Or.inl ⟨g, t + 1, rfl⟩)
    · rw [mul_assoc, ← pow_succ]
      exact Submodule.subset_span (Or.inr ⟨m, t + 1, rfl⟩)
  | zero =>
    rw [zero_mul]
    exact zero_mem _
  | add Ψ Ψ' _ _ ih ih' =>
    rw [add_mul]
    exact add_mem ih ih'
  | smul r Ψ _ ih =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r ih

/-- The span `KacMoody.Spanning.curlSpan` is stable under a further dot on the strand, before
the bubble. -/
theorem Zdot_mul_mem_curlSpan {a : X} {ur : List (Letter I)} {i : I} {v : List (Letter I)}
    {Ψ : Module.End k (UFam k α R a)} (hΨ : Ψ ∈ curlSpan h c a ur i v) :
    Zdot a ur i v * Ψ ∈ curlSpan h c a ur i v := by
  induction hΨ using Submodule.span_induction with
  | mem Ψ hΨ =>
    rcases hΨ with ⟨g, t, rfl⟩ | ⟨m, t, rfl⟩
    · have e : Zdot a ur i v * ZccwBub h c a ur i g ((1, i) :: v) =
          (ZccwBub h c a ur i g ((1, i) :: v) * Zdot a ur i v :
            Module.End k (UFam k α R a)) := by
        ext f : 1
        simpa using ((isSpanOp_ccwBub (α := α) (R := R) h c a i g).exch
          (isCellOp_dot a i).isSpanOp ur [] v f).symm
      rw [← mul_assoc, e, mul_assoc, ← pow_succ']
      exact Submodule.subset_span (Or.inl ⟨g, t + 1, rfl⟩)
    · have e : Zdot a ur i v * ZbubCCW a ur i m ((1, i) :: v) =
          (ZbubCCW a ur i m ((1, i) :: v) * Zdot a ur i v : Module.End k (UFam k α R a)) := by
        ext f : 1
        simpa using ((isSpanOp_bubCCW (α := α) (R := R) a i m).exch
          (isCellOp_dot a i).isSpanOp ur [] v f).symm
      rw [← mul_assoc, e, mul_assoc, ← pow_succ']
      exact Submodule.subset_span (Or.inr ⟨m, t + 1, rfl⟩)
  | zero =>
    rw [mul_zero]
    exact zero_mem _
  | add Ψ Ψ' _ _ ih ih' =>
    rw [mul_add]
    exact add_mem ih ih'
  | smul r Ψ _ ih =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r ih

section Curl

/-- A dot on the loop of a left curl, before the crossing, leaves the loop through the
crossing: it becomes a dot on the strand after the curl, up to a bubble. -/
theorem curlOp_succ_left [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (m₂ m₁ : ℕ) :
    (curlOp a ur i v (m₂ + 1) m₁ : Module.End k (UFam k α R a)) =
      curlOp a ur i v m₂ m₁ * Zdot a ur i v + ZbubCCW a ur i (m₂ + m₁) ((1, i) :: v) := by
  ext f : 1
  have h5 : ∀ g : UFam k α R a, Zdot a ((1, i) :: (-1, i) :: ur) i v
      (Zdot a ((-1, i) :: ur) i ((1, i) :: v) g) =
      Zdot a ((-1, i) :: ur) i ((1, i) :: v) (Zdot a ((1, i) :: (-1, i) :: ur) i v g) := fun g => by
    simpa using ((isCellOp_dot (α := α) (R := R) a i).exch (isCellOp_dot a i)
      ((-1, i) :: ur) [] v g).symm
  have h3 : Zdot a ((1, i) :: (-1, i) :: ur) i v (Zlcounit a ur i ((1, i) :: v) f) =
      Zlcounit a ur i ((1, i) :: v) (Zdot a ur i v f) := by
    simpa using ((isCellOp_lcounit (α := α) (R := R) a i).exch (isCellOp_dot a i)
      ur [] v f).symm
  rw [LinearMap.add_apply, Module.End.mul_apply, curlOp_apply, curlOp_apply, ZbubCCW_apply,
    pow_succ, Module.End.mul_apply, Zdot_Zcross a ((-1, i) :: ur) i v, map_add, map_add,
    pow_apply_comm_right h5, h3, P_Zdot_pow a _ _ _ _ _ (by simp),
    P_Zlcounit a _ _ _ _ _ (by simp), pow_add, Module.End.mul_apply]

/-- A dot on the loop of a left curl, after the crossing, leaves the loop through the
crossing: it becomes a dot on the strand before the curl, up to a bubble. -/
theorem curlOp_zero_succ [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (m₁ : ℕ) :
    (curlOp a ur i v 0 (m₁ + 1) : Module.End k (UFam k α R a)) =
      Zdot a ur i v * curlOp a ur i v 0 m₁ + ZbubCCW a ur i m₁ ((1, i) :: v) := by
  ext f : 1
  have h4 : ∀ g : UFam k α R a, Zunit a ur i ((1, i) :: v)
      (Zdot a ((1, i) :: (-1, i) :: ur) i v g) =
      Zdot a ur i v (Zunit a ur i ((1, i) :: v) g) := fun g => by
    simpa using (isCellOp_unit (α := α) (R := R) a i).exch (isCellOp_dot a i) ur [] v g
  have h2 := Zdot_Zcross' a ((-1, i) :: ur) i v
    ((Zdot a ((-1, i) :: ur) i ((1, i) :: v) ^ m₁) (Zlcounit a ur i ((1, i) :: v) f))
  rw [LinearMap.add_apply, Module.End.mul_apply, curlOp_apply, curlOp_apply, ZbubCCW_apply,
    pow_zero, Module.End.one_apply, Module.End.one_apply, pow_succ', Module.End.mul_apply,
    sub_eq_iff_eq_add.1 h2.symm, map_add, h4, P_Zdot_pow a _ _ _ _ _ (by simp),
    P_Zlcounit a _ _ _ _ _ (by simp)]

/-- A left curl with dots on its loop is a combination of bubbles on the left of the strand
and dots on the strand. -/
theorem curlOp_mem_curlSpan [HasCoreRel α Q R] [HasLeftRel α h Q c R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) (m₂ m₁ : ℕ) :
    (curlOp a ur i v m₂ m₁ : Module.End k (UFam k α R a)) ∈ curlSpan h c a ur i v := by
  induction m₂ with
  | zero =>
    induction m₁ with
    | zero =>
      have e : (curlOp a ur i v 0 0 : Module.End k (UFam k α R a)) =
          ∑ g ∈ Finset.range (h i (wordAct (act α) ((1, i) :: v) a) + 1).toNat,
            ZccwBub h c a ur i g ((1, i) :: v) *
              Zdot a ur i v ^ ((h i (wordAct (act α) ((1, i) :: v) a) + 1).toNat - 1 - g) := by
        ext f : 1
        rw [curlOp_apply, pow_zero, Module.End.one_apply, Module.End.one_apply,
          Zunit_Zcross_Zlcounit, LinearMap.sum_apply]
        rfl
      rw [e]
      exact sum_mem fun g _ => Submodule.subset_span (Or.inl ⟨g, _, rfl⟩)
    | succ m₁ ih =>
      rw [curlOp_zero_succ]
      exact add_mem (Zdot_mul_mem_curlSpan ih)
        (Submodule.subset_span (Or.inr ⟨m₁, 0, by rw [pow_zero, mul_one]⟩))
  | succ m₂ ih =>
    rw [curlOp_succ_left]
    exact add_mem (mul_Zdot_mem_curlSpan ih)
      (Submodule.subset_span (Or.inr ⟨_, 0, by rw [pow_zero, mul_one]⟩))

end Curl

section Trace

variable [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))

/-- The span of the operators of the arrows of `B` from `E_x` to `E_y`, between the words
`ur.reverse` and `v`, after polynomials in the bubbles of colour `i` on their left. -/
def traceSpan (a : X) (ur v : List (Letter I)) (i : I) (x y : List I) :
    Submodule k (Module.End k (UFam k α R a)) :=
  Submodule.span k {Ψ | ∃ D ∈ Algebra.adjoin k (bubAt k α R a ur i (upWord x ++ v)),
    ∃ p : HalfHom Q x y, Ψ = D * upOp hQ0 hQs a ur v x y p}

/-- Dots on the first strand followed by the operator of an arrow of `B` are the operator of
an arrow of `B`. -/
theorem exists_Zdot_pow_mul_upOp (a : X) (ur v : List (Letter I)) (i : I) {w y : List I}
    (t : ℕ) (p : HalfHom Q (i :: w) y) :
    ∃ p' : HalfHom Q (i :: w) y,
      Zdot a ur i (upWord w ++ v) ^ t * upOp hQ0 hQs a ur v (i :: w) y p =
        (upOp hQ0 hQs a ur v (i :: w) y p' : Module.End k (UFam k α R a)) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk p
  exact ⟨Hom₂.mk _ (halfDot k [] i w ^ t * m)
    (mul_mem_cells (pow_mem_cells (halfDot_mem_halfCells [] i w) t) hm), by
      rw [upOp_mk, upOp_mk, upCellOp_halfDot_pow_mul]⟩

/-- An arrow of `B`, a combination of bubbles of colour `i` on the left of a first strand `E_i`
and of dots on this strand, and another arrow of `B`, compose to a combination of arrows of `B`
after polynomials in the bubbles on their left. -/
theorem upOp_mul_mul_upOp_mem_traceSpan (a : X) (ur v : List (Letter I)) (i : I)
    {x w y : List I} (p₂ : HalfHom Q x (i :: w)) (p₁ : HalfHom Q (i :: w) y)
    {Ψ : Module.End k (UFam k α R a)} (hΨ : Ψ ∈ curlSpan h c a ur i (upWord w ++ v)) :
    upOp hQ0 hQs a ur v x (i :: w) p₂ * Ψ * upOp hQ0 hQs a ur v (i :: w) y p₁ ∈
      traceSpan (α := α) (R := R) hQ0 hQs a ur v i x y := by
  induction hΨ using Submodule.span_induction with
  | mem Ψ hΨ =>
    rcases hΨ with ⟨g, t, rfl⟩ | ⟨m, t, rfl⟩
    · obtain ⟨p', hp'⟩ := exists_Zdot_pow_mul_upOp (α := α) (R := R) hQ0 hQs a ur v i t p₁
      have e : upOp hQ0 hQs a ur v x (i :: w) p₂ *
            ZccwBub h c a ur i g ((1, i) :: (upWord w ++ v)) =
          (ZccwBub h c a ur i g (upWord x ++ v) * upOp hQ0 hQs a ur v x (i :: w) p₂ :
            Module.End k (UFam k α R a)) := by
        ext f : 1
        simpa using ((isSpanOp_ccwBub (α := α) (R := R) h c a i g).exch_upOp hQ0 hQs ur v
          p₂ f).symm
      rw [← mul_assoc, e, mul_assoc, mul_assoc, hp', ← upOp_comp]
      obtain ⟨D, hD, hDe⟩ := exists_ZccwBub_mul_eq (h := h) (c := c) a ur i g (upWord x ++ v)
        (P_mul_upOp (α := α) (R := R) hQ0 hQs a ur v (Hom₂.comp p₂ p'))
      rw [hDe]
      exact Submodule.subset_span ⟨D, hD, _, rfl⟩
    · obtain ⟨p', hp'⟩ := exists_Zdot_pow_mul_upOp (α := α) (R := R) hQ0 hQs a ur v i t p₁
      have e : upOp hQ0 hQs a ur v x (i :: w) p₂ *
            ZbubCCW a ur i m ((1, i) :: (upWord w ++ v)) =
          (ZbubCCW a ur i m (upWord x ++ v) * upOp hQ0 hQs a ur v x (i :: w) p₂ :
            Module.End k (UFam k α R a)) := by
        ext f : 1
        simpa using ((isSpanOp_bubCCW (α := α) (R := R) a i m).exch_upOp hQ0 hQs ur v
          p₂ f).symm
      rw [← mul_assoc, e, mul_assoc, mul_assoc, hp', ← upOp_comp]
      exact Submodule.subset_span ⟨_, Algebra.subset_adjoin ⟨m, Or.inr rfl⟩, _, rfl⟩
  | zero =>
    rw [mul_zero, zero_mul]
    exact zero_mem _
  | add Ψ Ψ' _ _ ih ih' =>
    rw [mul_add, add_mul]
    exact add_mem ih ih'
  | smul r Ψ _ ih =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ r ih

/-- The closure of the first strand of `x^m ⊗ p`, by a unit `η_i` below and a cap `ε'_i` above
on its left, is the counterclockwise bubble with `m` dots on the left of `p`. -/
theorem Zunit_mul_upOp_headCell_mul_Zlcounit (a : X) (ur v : List (Letter I)) (i : I)
    {x y : List I} (m : ℕ) {p : PreCell k I (HalfGen I)} (hp : p ∈ halfCells k x y)
    (hm : halfDot k [] i x ^ m * whisk k [i] [] p ∈ halfCells k (i :: x) (i :: y)) :
    Zunit a ur i (upWord x ++ v) *
        upOp hQ0 hQs a ((-1, i) :: ur) v (i :: x) (i :: y) (Hom₂.mk _ _ hm) *
        Zlcounit a ur i (upWord y ++ v) =
      (ZbubCCW a ur i m (upWord x ++ v) * upOp hQ0 hQs a ur v x y (Hom₂.mk _ p hp) :
        Module.End k (UFam k α R a)) := by
  ext g : 1
  have e1 : upOp hQ0 hQs a ((1, i) :: (-1, i) :: ur) v x y (Hom₂.mk _ p hp)
        (Zlcounit a ur i (upWord y ++ v) g) =
      Zlcounit a ur i (upWord x ++ v) (upOp hQ0 hQs a ur v x y (Hom₂.mk _ p hp) g) := by
    simpa using ((isCellOp_lcounit (α := α) (R := R) a i).isSpanOp.exch_upOp hQ0 hQs ur v
      (Hom₂.mk _ p hp) g).symm
  rw [upOp_mk, upCellOp_halfDot_pow_mul, upCellOp_whisk_cons, ← upOp_mk hQ0 hQs _ _ _ hp,
    Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    e1, ZbubCCW_apply]

/-- The closure of the first strand of `(x^m₂ ⊗ p₂) ; (τ_ii E_w) ; (x^m₁ ⊗ p₁)`, by a unit
`η_i` below and a cap `ε'_i` above on its left, is the left curl with dots between `p₂` and
`p₁`. -/
theorem Zunit_mul_upOp_cross_mul_Zlcounit (a : X) (ur v : List (Letter I)) (i : I)
    {x w y : List I} (m₂ m₁ : ℕ) {p₂ p₁ : PreCell k I (HalfGen I)}
    (hp₂ : p₂ ∈ halfCells k x (i :: w)) (hp₁ : p₁ ∈ halfCells k (i :: w) y)
    (hm₂ : halfDot k [] i x ^ m₂ * whisk k [i] [] p₂ ∈ halfCells k (i :: x) (i :: i :: w))
    (hm₁ : halfDot k [] i (i :: w) ^ m₁ * whisk k [i] [] p₁ ∈
      halfCells k (i :: i :: w) (i :: y)) :
    Zunit a ur i (upWord x ++ v) *
        (upOp hQ0 hQs a ((-1, i) :: ur) v (i :: x) (i :: i :: w) (Hom₂.mk _ _ hm₂) *
          Zcross a ((-1, i) :: ur) i i (upWord w ++ v) *
          upOp hQ0 hQs a ((-1, i) :: ur) v (i :: i :: w) (i :: y) (Hom₂.mk _ _ hm₁)) *
        Zlcounit a ur i (upWord y ++ v) =
      (upOp hQ0 hQs a ur v x (i :: w) (Hom₂.mk _ p₂ hp₂) *
          curlOp a ur i (upWord w ++ v) m₂ m₁ *
          upOp hQ0 hQs a ur v (i :: w) y (Hom₂.mk _ p₁ hp₁) : Module.End k (UFam k α R a)) := by
  ext g : 1
  have e1 : upOp hQ0 hQs a ((1, i) :: (-1, i) :: ur) v (i :: w) y (Hom₂.mk _ p₁ hp₁)
        (Zlcounit a ur i (upWord y ++ v) g) =
      Zlcounit a ur i (upWord (i :: w) ++ v)
        (upOp hQ0 hQs a ur v (i :: w) y (Hom₂.mk _ p₁ hp₁) g) := by
    simpa using ((isCellOp_lcounit (α := α) (R := R) a i).isSpanOp.exch_upOp hQ0 hQs ur v
      (Hom₂.mk _ p₁ hp₁) g).symm
  have e2 : ∀ F : UFam k α R a, Zdot a ((-1, i) :: ur) i (upWord x ++ v)
        (upOp hQ0 hQs a ((1, i) :: (-1, i) :: ur) v x (i :: w) (Hom₂.mk _ p₂ hp₂) F) =
      upOp hQ0 hQs a ((1, i) :: (-1, i) :: ur) v x (i :: w) (Hom₂.mk _ p₂ hp₂)
        (Zdot a ((-1, i) :: ur) i (upWord (i :: w) ++ v) F) := fun F => by
    simpa using (isCellOp_dot (α := α) (R := R) a i).isSpanOp.exch_upOp hQ0 hQs
      ((-1, i) :: ur) v (Hom₂.mk _ p₂ hp₂) F
  have e3 : ∀ F : UFam k α R a, Zunit a ur i (upWord x ++ v)
        (upOp hQ0 hQs a ((1, i) :: (-1, i) :: ur) v x (i :: w) (Hom₂.mk _ p₂ hp₂) F) =
      upOp hQ0 hQs a ur v x (i :: w) (Hom₂.mk _ p₂ hp₂)
        (Zunit a ur i (upWord (i :: w) ++ v) F) := fun F => by
    simpa using (isCellOp_unit (α := α) (R := R) a i).isSpanOp.exch_upOp hQ0 hQs ur v
      (Hom₂.mk _ p₂ hp₂) F
  rw [upOp_mk, upOp_mk, upCellOp_halfDot_pow_mul, upCellOp_halfDot_pow_mul, upCellOp_whisk_cons,
    upCellOp_whisk_cons, ← upOp_mk hQ0 hQs _ _ _ hp₂, ← upOp_mk hQ0 hQs _ _ _ hp₁]
  simp only [Module.End.mul_apply]
  rw [e1, pow_apply_comm_left e2, e3, curlOp_apply]
  rfl

/-- The closure of the first strand of an arrow of `B` in which the first strand crosses the
second one once is a combination of arrows of `B` after polynomials in the bubbles on their
left. -/
theorem Zunit_mul_upOp_cross_mul_Zlcounit_mem [HasLeftRel α h Q c R] (a : X)
    (ur v : List (Letter I)) (i : I) {x w y : List I} {f₂ : HalfHom Q (i :: x) (i :: i :: w)}
    (hf₂ : f₂ ∈ headArrows Q (i :: x) (i :: i :: w)) {f₁ : HalfHom Q (i :: i :: w) (i :: y)}
    (hf₁ : f₁ ∈ headArrows Q (i :: i :: w) (i :: y)) :
    Zunit a ur i (upWord x ++ v) *
        (upOp hQ0 hQs a ((-1, i) :: ur) v (i :: x) (i :: i :: w) f₂ *
          Zcross a ((-1, i) :: ur) i i (upWord w ++ v) *
          upOp hQ0 hQs a ((-1, i) :: ur) v (i :: i :: w) (i :: y) f₁) *
        Zlcounit a ur i (upWord y ++ v) ∈ traceSpan (α := α) (R := R) hQ0 hQs a ur v i x y := by
  induction hf₂ using Submodule.span_induction with
  | mem f₂ hf₂ =>
    obtain ⟨i₂, x₂, z₂, m₂, p₂, hm₂, hx₂, hz₂, hp₂, rfl⟩ := hf₂
    cases hx₂
    cases hz₂
    induction hf₁ using Submodule.span_induction with
    | mem f₁ hf₁ =>
      obtain ⟨i₁, x₁, z₁, m₁, p₁, hm₁, hx₁, hz₁, hp₁, rfl⟩ := hf₁
      cases hx₁
      cases hz₁
      rw [Zunit_mul_upOp_cross_mul_Zlcounit hQ0 hQs a ur v i m₂ m₁ hp₂ hp₁ hm₂ hm₁]
      exact upOp_mul_mul_upOp_mem_traceSpan (h := h) (c := c) hQ0 hQs a ur v i _ _
        (curlOp_mem_curlSpan a ur i _ m₂ m₁)
    | zero =>
      rw [map_zero, mul_zero, mul_zero, zero_mul]
      exact zero_mem _
    | add f f' _ _ ih ih' =>
      rw [map_add, mul_add, mul_add, add_mul]
      exact add_mem ih ih'
    | smul r f _ ih =>
      rw [map_smul, mul_smul_comm, mul_smul_comm, smul_mul_assoc]
      exact Submodule.smul_mem _ r ih
  | zero =>
    rw [map_zero, zero_mul, zero_mul, mul_zero, zero_mul]
    exact zero_mem _
  | add f f' _ _ ih ih' =>
    rw [map_add, add_mul, add_mul, mul_add, add_mul]
    exact add_mem ih ih'
  | smul r f _ ih =>
    rw [map_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ r ih

/-- **The left partial trace.** The closure of the first strand of an arrow of `B` from
`E_i E_x` to `E_i E_y`, by a unit `η_i` below and a cap `ε'_i` above on its left, is a
combination of arrows of `B` from `E_x` to `E_y` after polynomials in the bubbles of colour `i`
on their left. -/
theorem trace_mem_traceSpan [HasLeftRel α h Q c R] (a : X) (ur v : List (Letter I)) (i : I)
    (x y : List I) (f : HalfHom Q (i :: x) (i :: y)) :
    Zunit a ur i (upWord x ++ v) * upOp hQ0 hQs a ((-1, i) :: ur) v (i :: x) (i :: y) f *
        Zlcounit a ur i (upWord y ++ v) ∈ traceSpan (α := α) (R := R) hQ0 hQs a ur v i x y := by
  have key : headArrows Q (i :: x) (i :: y) ⊔ headCrossArrows Q i x y ≤
      (traceSpan (α := α) (R := R) hQ0 hQs a ur v i x y).comap
        ((LinearMap.mulRight k (Zlcounit a ur i (upWord y ++ v))).comp
          ((LinearMap.mulLeft k (Zunit a ur i (upWord x ++ v))).comp
            (upOp hQ0 hQs a ((-1, i) :: ur) v (i :: x) (i :: y)))) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i', x', z', m, p, hm, hx, hz, hp, rfl⟩
      cases hx
      cases hz
      change (Zunit a ur i (upWord x ++ v) *
        upOp hQ0 hQs a ((-1, i) :: ur) v (i :: x) (i :: y) (Hom₂.mk _ _ hm) *
        Zlcounit a ur i (upWord y ++ v) : Module.End k (UFam k α R a)) ∈
          traceSpan (α := α) (R := R) hQ0 hQs a ur v i x y
      rw [Zunit_mul_upOp_headCell_mul_Zlcounit hQ0 hQs a ur v i m hp hm]
      exact Submodule.subset_span ⟨_, Algebra.subset_adjoin ⟨m, Or.inr rfl⟩, _, rfl⟩
    · rintro _ ⟨w, f₂, f₁, hf₂, hf₁, rfl⟩
      change (Zunit a ur i (upWord x ++ v) *
        upOp hQ0 hQs a ((-1, i) :: ur) v (i :: x) (i :: y)
          (Hom₂.comp (Hom₂.comp f₂ (Hom₂.mk _ _ (halfCross_nil_mem_halfCells i i w))) f₁) *
        Zlcounit a ur i (upWord y ++ v) : Module.End k (UFam k α R a)) ∈
          traceSpan (α := α) (R := R) hQ0 hQs a ur v i x y
      rw [upOp_comp, upOp_comp, upOp_mk, upCellOp_halfCross_nil]
      exact Zunit_mul_upOp_cross_mul_Zlcounit_mem (h := h) (c := c) hQ0 hQs a ur v i hf₂ hf₁
  exact key (mem_headArrows_sup hQs i x y f)

include hQ0 hQs in
/-- **The left partial trace of the normal forms**: in a 2-category presented with the
generators of Khovanov and Lauda whose relations contain the common relations, for a matrix `Q`
with zero diagonal and `Q_ts(u, v) = Q_st(v, u)`, and those of `KacMoody.extendedRel`, a unit `η_i`
between `F_b` and `E_x` followed by a normal form at `F_b F_i E_i E_x` is a normal form at
`F_b E_x`, as soon as the normal forms at `F_b E_x` are stable under the bubbles of colour `i`
between `F_b` and `E_x`. -/
theorem unitBase [HasLeftRel α h Q c R] (a : X) : UnitBase k α R a := by
  intro br x i T B hbub hT hB
  obtain ⟨f, rfl⟩ := hT.exists_upOp hQ0 hQs
  have key := trace_mem_traceSpan (α := α) (R := R) (h := h) (c := c) hQ0 hQs a (Fword br) []
    i x br f
  rw [List.append_nil, List.append_nil] at key
  have e : Zunit a (Fword br) i (Eword x)
        (upOp hQ0 hQs a (Fword (i :: br)) [] (i :: x) (i :: br) f
          (capsOp a (i :: br) (B (seed k α R a)))) =
      (Zunit a (Fword br) i (upWord x) *
          upOp hQ0 hQs a ((-1, i) :: Fword br) [] (i :: x) (i :: br) f *
          Zlcounit a (Fword br) i (upWord br) : Module.End k (UFam k α R a))
        (capsOp a br (B (seed k α R a))) :=
    rfl
  rw [e]
  refine Submodule.span_induction (p := fun Ψ _ =>
    NF a ((Fword br).reverse ++ Eword x) (Ψ (capsOp a br (B (seed k α R a))))) ?_ ?_ ?_ ?_ key
  · rintro Ψ ⟨D, hD, p, rfl⟩
    rw [List.append_nil] at hD
    rw [Module.End.mul_apply]
    exact NF.adjoin_bubAt hbub hD (NF.base br x _ B (posOp_upOp hQ0 hQs a (Fword br) p) hB)
  · rw [LinearMap.zero_apply]
    exact NF.zero _
  · intro Ψ Ψ' _ _ ih ih'
    rw [LinearMap.add_apply]
    exact NF.add _ _ _ ih ih'
  · intro r Ψ _ ih
    rw [LinearMap.smul_apply]
    exact NF.smul _ r _ ih

end Trace

end Spanning

end KacMoody
