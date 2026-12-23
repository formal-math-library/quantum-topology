/-
The variables of all pairs of cusps are positive in the cluster of every triangulation.
-/
import Canon.Lemmas.Cluster.Farey.DeckTrace
import Canon.Lemmas.FareySet.Faces

/-!
# Pairs of cusps and the edges of another triangulation

A cusp model gives a variable to every pair of cusps, and a trace to every deck transformation.
If a subsemiring contains the coefficients and, with their inverses, the variables at the edges of
some lifted triangulation, then it contains the variables of all pairs of cusps.  It also contains
the normalised trace of a deck transformation that shifts some edge along its axis.

## Main results

* `FurtherTheorems.LoopPositivity.induction_pair`: induction over the edges crossed by a pair.
* `FurtherTheorems.LoopPositivity.clusterVar_mem`: the variables of all pairs.
* `FurtherTheorems.LoopPositivity.exists_normalized_trace_mem`: the traces.
-/

open FareySet FareySet.IdealTriangulation ClusterAlgebra Cluster Cluster.Farey

namespace FurtherTheorems.LoopPositivity

section Pairs

variable {S X G C ι : Type*} [TopologicalSpace S] [TopologicalSpace X] [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G X] [SimplyConnectedSpace X]
  {p : X → S} {cusp : C → Filter X} (V : FareySet.IdealTriangulation G p cusp ι)

/-- **Induction over the edges that a pair of cusps crosses.**  The first triangle that the pair
`a b` enters has the far side `x y`, and the pairs `x b` and `b y` cross fewer edges. -/
theorem induction_pair {Q : C → C → Prop} (hedge : ∀ a b, V.IsEdge s(a, b) → Q a b)
    (hstep : ∀ a x b y, sbtw a x b → sbtw b y a → V.IsEdge s(a, x) → V.IsEdge s(a, y) →
      V.IsEdge s(x, y) → Q x b → Q y b → Q a b) {a b : C} (hab : a ≠ b) : Q a b := by
  induction hn : {t : Sym2 C | (V.label t).isSome ∧ Crosses s(a, b) t}.ncard using
    Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases he : V.IsEdge s(a, b)
    · exact hedge a b he
    obtain ⟨x, y, hx, hy, hxy, hax, hay⟩ := V.exists_first_crossed hab he
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
    have key : ∀ z, z = x ∨ z = y → {t : Sym2 C | (V.label t).isSome ∧ Crosses s(z, b) t} ⊂
        {t : Sym2 C | (V.label t).isSome ∧ Crosses s(a, b) t} := by
      intro z hz
      have hzxy : z ∈ s(x, y) := by
        rcases hz with rfl | rfl
        exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
      refine (Set.ssubset_iff_of_subset ?_).mpr
        ⟨s(x, y), ⟨hxy, crosses_iff.2 (Or.inl ⟨hx, hy⟩)⟩, fun ht =>
          not_crosses_of_mem (Sym2.mem_mk_left z b) hzxy ht.2⟩
      intro t
      induction t using Sym2.ind with
      | _ r r' =>
        rintro ⟨ht, hc⟩
        have n1 := V.not_crosses _ _ ht hax
        have n2 := V.not_crosses _ _ ht hxy
        have n3 := V.not_crosses _ _ ht hay
        refine ⟨ht, ?_⟩
        have := hbot x; have := hbot y; have := hbot b; have := hbot r; have := hbot r'
        simp only [crosses_iff, hL] at hc n1 n2 n3 hx hy ⊢
        rcases hz with rfl | rfl <;> grind
    have lt : ∀ z, z = x ∨ z = y →
        {t : Sym2 C | (V.label t).isSome ∧ Crosses s(z, b) t}.ncard < n := fun z hz =>
      hn ▸ Set.ncard_lt_ncard (key z hz) (V.finite_crosses _)
    exact hstep a x b y hx hy hax hay hxy
      (ih _ (lt x (Or.inl rfl)) (fun e => sbtw_irrefl_right (e ▸ hx)) rfl)
      (ih _ (lt y (Or.inr rfl)) (fun e => sbtw_irrefl_left (e ▸ hy)) rfl)

end Pairs

section Values

variable {D L : Type*} [Field L] {H : Chart D L} {P F : Type*} [CoefficientSemifield P] [Field F]
  (E : H.Evaluation P F)

/-- The normalised value of a positive element is not zero. -/
theorem normalized_ne_zero {a : L} (ha : a ∈ H.pos) : E.normalized a ≠ 0 :=
  div_ne_zero (E.toF_ne_zero ha) (E.coeff_ne_zero _)

/-- The normalised value of a quotient of positive elements. -/
theorem normalized_div {a b : L} (ha : a ∈ H.pos) (hb : b ∈ H.pos) :
    E.normalized (a / b) = E.normalized a / E.normalized b := by
  rw [eq_div_iff (normalized_ne_zero E hb), ← E.normalized_mul (H.pos.div_mem ha hb) hb,
    div_mul_cancel₀ _ (H.pos.ne_zero hb)]

/-- The normalised value of a sum of positive elements is a combination of theirs with
coefficients in the semifield. -/
theorem normalized_add {a b : L} (ha : a ∈ H.pos) (hb : b ∈ H.pos) :
    E.normalized (a + b) = E.coeff (E.toP a / (E.toP a + E.toP b)) * E.normalized a +
      E.coeff (E.toP b / (E.toP a + E.toP b)) * E.normalized b := by
  simp only [Chart.Evaluation.normalized, E.toF_add ha hb, E.toP_add ha hb, map_div]
  have := E.coeff_ne_zero (E.toP a)
  have := E.coeff_ne_zero (E.toP b)
  field_simp

end Values

section Model

variable {D L : Type*} [Field L] {H : Chart D L} {G C κ : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {label : Sym2 C → Option κ} {π : C × C × C → D} (M : CuspModel H G label π)
  [Finite D] {P F : Type*} [CoefficientSemifield P] [Field F] (E : H.Evaluation P F)
  {R : Subsemiring F}

/-- **The variables of all pairs of cusps** lie in every subsemiring with the coefficients and the
variables at the edges of one triangulation and their inverses. -/
theorem clusterVar_mem {S X ι : Type*} [TopologicalSpace S] [TopologicalSpace X] [MulAction G X]
    [SimplyConnectedSpace X] {p : X → S} {cusp : C → Filter X}
    (V : FareySet.IdealTriangulation G p cusp ι) (hc : ∀ a, E.coeff a ∈ R)
    (hV : ∀ a b, V.IsEdge s(a, b) → M.clusterVar E (a, false) (b, false) ∈ R ∧
      (M.clusterVar E (a, false) (b, false))⁻¹ ∈ R) {a b : C} (hab : a ≠ b) :
    M.clusterVar E (a, false) (b, false) ∈ R := by
  refine induction_pair V (Q := fun a b => M.clusterVar E (a, false) (b, false) ∈ R)
    (fun a b h => (hV a b h).1) (fun a x b y hx hy hax hay hxy h1 h2 => ?_) hab
  have key := M.clusterVar_mul_clusterVar E (p := (a, false)) (q := (x, false)) (r := (b, false))
    (s := (y, false)) hx hy
  have hne : M.clusterVar E (x, false) (y, false) ≠ 0 :=
    normalized_ne_zero E (H.length_mem (M.apart (p := (x, false)) (q := (y, false)) hxy.ne))
  set K := M.coefficient E (a, false) (x, false) (b, false) (y, false)
  have hK : (E.coeff (K + 1))⁻¹ ∈ R := by
    have h := hc (K + 1)⁻¹
    rwa [map_inv] at h
  rw [← eq_div_iff hne, div_eq_mul_inv, div_eq_mul_inv] at key
  show M.clusterVar E (a, false) (b, false) ∈ R
  rw [key]
  refine R.mul_mem (R.mul_mem (R.add_mem (R.mul_mem (hc _) (R.mul_mem (hV _ _ hax).1 ?_))
    (R.mul_mem (hV _ _ hay).1 h1)) hK) (hV _ _ hxy).2
  rw [M.clusterVar_comm]
  exact h2

/-- **The trace of a deck transformation** that shifts the pair `a b` along its axis is, up to a
sign, a positive element whose normalised value lies in every subsemiring with the coefficients,
the inverse of the variable of `a b`, and the variables of the two pairs of one end and the
translate of the other. -/
theorem exists_normalized_trace_mem {g : G} {γ : List Move} (hγ : M.IsDeckWord g γ) {a b : C}
    (h1 : sbtw a (g • a) (g • b)) (h2 : sbtw (g • b) b a) (hc : ∀ a, E.coeff a ∈ R)
    (hab : (M.clusterVar E (a, false) (b, false))⁻¹ ∈ R)
    (hl : M.clusterVar E (g • a, false) (b, false) ∈ R)
    (hr : M.clusterVar E (a, false) (g • b, false) ∈ R) :
    ∃ t ∈ H.pos, (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ H.wordTrace M.base γ = (ε : L) * t) ∧
      E.normalized t ∈ R := by
  set d := M.base with hd
  set p := M.tagged (a, false) with hp
  set q := M.tagged (b, false) with hq
  set p₁ := M.tagged (g • a, false) with hp₁
  set q₁ := M.tagged (g • b, false) with hq₁
  have hsp : Chart.SameTagged (Chart.translate γ p) p₁ := ⟨hγ.2 a, rfl⟩
  have hsq : Chart.SameTagged (Chart.translate γ q) q₁ := ⟨hγ.2 b, rfl⟩
  have ne1 : g • a ≠ b := by
    rintro e
    rw [e] at h1
    exact sbtw_asymm h1 h2
  have ne2 : a ≠ g • b := fun e => sbtw_irrefl_left_right (e ▸ h1)
  have ne3 : a ≠ b := fun e => sbtw_irrefl_right (e ▸ h2)
  have ap : Chart.Apart p q := M.apart ne3
  have ap1 : Chart.Apart p₁ q := M.apart ne1
  have ap2 : Chart.Apart p q₁ := M.apart ne2
  -- the translates and the marked cusps differ by signs
  obtain ⟨ε₁, hε₁, m₁, hm₁, e₁⟩ := hsp.exists_length_eq (C := H) d
  obtain ⟨ε₂, hε₂, m₂, hm₂, e₂⟩ := hsq.exists_length_eq (C := H) d
  have swap : ∀ r s, H.intLength d s r = -H.intLength d r s := fun r s => det₂_swap _ _
  have i1 : H.intLength d p₁ q = ε₁ * H.intLength d (Chart.translate γ p) q := (e₁ q).2
  have i2 : H.intLength d p q₁ = ε₂ * H.intLength d p (Chart.translate γ q) := by
    rw [swap q₁ p, (e₂ p).2, swap p (Chart.translate γ q)]
    ring
  have i3 : H.intLength d p₁ q₁ = ε₁ * ε₂ * H.intLength d p q := by
    rw [(e₁ q₁).2, swap q₁, (e₂ _).2, swap (Chart.translate γ p), (H.length_translate d hγ.1 p q).2]
    ring
  have hpos := (M.crosses (p := (a, false)) (q := (g • a, false)) (r := (g • b, false))
    (s := (b, false)) h1 h2).2
  simp only [← hp, ← hq, ← hp₁, ← hq₁, ← hd, i1, i2, i3] at hpos
  have hN : 0 < H.intLength d (Chart.translate γ p) q * H.intLength d p (Chart.translate γ q) := by
    refine pos_of_mul_pos_left (b := (ε₁ * ε₂ * H.intLength d p q) ^ 2) ?_ (sq_nonneg _)
    linarith
  -- the signs
  have hu : ∀ {n : ℤ}, n ≠ 0 → ((n.sign : ℤ) : L) * n.sign = 1 := fun {n} hn => by
    rcases lt_or_gt_of_ne hn with h | h
    · simp [Int.sign_eq_neg_one_of_neg h]
    · simp [Int.sign_eq_one_of_pos h]
  have hs : ((H.intLength d (Chart.translate γ p) q).sign : L) =
      (H.intLength d p (Chart.translate γ q)).sign := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hN with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [Int.sign_eq_one_of_pos h, Int.sign_eq_one_of_pos h']
    · rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_of_neg h']
  have ap1' : Chart.Apart (Chart.translate γ p) q := hsp.symm.apart ap1
  have ap2' : Chart.Apart p (Chart.translate γ q) := (hsq.symm.apart ap2.symm).symm
  have hv : ∀ r, H.vec d (Chart.translate γ r) = H.act d γ (H.vec d r) := fun r => by
    rw [H.vec_eq, H.vec_eq, Chart.translate, H.dest_append, hγ.1, H.act_append, hγ.1]
  have htr : H.wordTrace d γ * H.signedLength d p q =
      H.signedLength d (Chart.translate γ p) q + H.signedLength d p (Chart.translate γ q) := by
    simp only [Chart.signedLength, hv]
    linear_combination -H.x d * H.det₂_act_add d γ (H.vec d p) (H.vec d q)
  have m0 := H.length_mem (d := d) ap
  have m1 := H.length_mem (d := d) ap1'
  have m2 := H.length_mem (d := d) ap2'
  refine ⟨(H.length d (Chart.translate γ p) q + H.length d p (Chart.translate γ q)) /
    H.length d p q, H.pos.div_mem (H.pos.add_mem m1 m2) m0,
    ⟨(H.intLength d p (Chart.translate γ q)).sign * (H.intLength d p q).sign, ?_, ?_⟩, ?_⟩
  · have hu' : ∀ {n : ℤ}, n ≠ 0 → n.sign = 1 ∨ n.sign = -1 := fun {n} hn => by
      rcases lt_or_gt_of_ne hn with h | h
      · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
      · exact Or.inl (Int.sign_eq_one_of_pos h)
    rcases hu' (H.intLength_ne_zero (d := d) ap2') with h | h <;>
      rcases hu' (H.intLength_ne_zero (d := d) ap) with h' | h' <;> simp [h, h']
  · have s0 := hu (H.intLength_ne_zero (d := d) ap)
    have s2 := hu (H.intLength_ne_zero (d := d) ap2')
    rw [← mul_div_assoc, eq_div_iff (H.pos.ne_zero m0)]
    simp only [Chart.length, hs]
    push_cast
    linear_combination ((H.intLength d p q).sign : L) * htr -
      ((H.intLength d p q).sign : L) * (H.signedLength d (Chart.translate γ p) q +
        H.signedLength d p (Chart.translate γ q)) * s2
  · rw [normalized_div E (H.pos.add_mem m1 m2) m0, normalized_add E m1 m2, div_eq_mul_inv]
    refine R.mul_mem (R.add_mem (R.mul_mem (hc _) ?_) (R.mul_mem (hc _) ?_)) hab
    · rwa [← show M.clusterVar E (g • a, false) (b, false) =
        E.normalized (H.length d (Chart.translate γ p) q) from E.clusterVar_congr hsp ap1']
    · rwa [← show M.clusterVar E (a, false) (g • b, false) =
        E.normalized (H.length d p (Chart.translate γ q)) from by
          rw [CuspModel.clusterVar, E.clusterVar_comm, E.clusterVar_congr hsq ap2'.symm,
            E.clusterVar_comm]; rfl]

end Model

end FurtherTheorems.LoopPositivity
