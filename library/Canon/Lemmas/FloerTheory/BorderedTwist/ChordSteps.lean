/-
The identity bimodule of a pointed matched circle as twist data.
-/
import Canon.Lemmas.BorderedFloer.Twist.Basic
import Canon.Lemmas.FloerTheory.BorderedTwist.ChordProducts

/-!
# Chord steps and their Maurer–Cartan equation

A step is a rising chord with a set of pairs from which it leaves to a free pair.  The elements of
a step in `A(Z)` and of its mirror image in `A(-Z)` form twist data.  The argument is made for any
two circles that mirror each other, so the splittings of the chords on one side follow from those
on the other.

## Main definition

* `FloerTheory.BorderedTwist.chordSteps Z`: the twist data of the steps.
-/

namespace FloerTheory.BorderedTwist

open BorderedFloer BorderedFloer.MatchedAlgebra BorderedFloer.Strand Finset

variable {k : ℕ} {Z W : PointedMatchedCircle k}

/-- The mirror image of a chord. -/
def mirror {n : ℕ} (c : Fin n × Fin n) : Fin n × Fin n :=
  (c.2.rev, c.1.rev)

/-- Mirroring twice gives the chord back. -/
@[simp]
theorem mirror_mirror {n : ℕ} (c : Fin n × Fin n) : mirror (mirror c) = c := by
  simp [mirror]

variable (k) in
/-- The rising chords. -/
def rising : Finset (Fin (4 * k) × Fin (4 * k)) :=
  univ.filter fun c => c.1 < c.2

/-- A chord rises exactly when it is in `rising`. -/
theorem mem_rising {c : Fin (4 * k) × Fin (4 * k)} : c ∈ rising k ↔ c.1 < c.2 := by
  simp [rising]

/-- The mirror image of a rising chord rises. -/
theorem mirror_mem_rising {c : Fin (4 * k) × Fin (4 * k)} (hc : c ∈ rising k) :
    mirror c ∈ rising k :=
  mem_rising.2 (Fin.rev_lt_rev.2 (mem_rising.1 hc))

section Pairing

variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]
  (Φ : MatchedAlgebra Z →ₗ[ZMod 2] MatchedAlgebra W →ₗ[ZMod 2] R) (s : Finset (Fin (2 * k)))

/-- A bilinear form on the summands of complementary sets of pairs. -/
noncomputable def pairing (α : MatchedAlgebra Z) (β : MatchedAlgebra W) : R :=
  Φ (idempotent Z s * α) (idempotent W sᶜ * β)

/-- The pairing of a product of chords with that of the mirror images. -/
noncomputable def crossTerm (c d : Fin (4 * k) × Fin (4 * k)) : R :=
  pairing Φ s (chordElement Z {c} * chordElement Z {d})
    (chordElement W {mirror c} * chordElement W {mirror d})

/-- Reading the pairing from the other side. -/
theorem pairing_flip (α : MatchedAlgebra Z) (β : MatchedAlgebra W) :
    pairing Φ.flip sᶜ β α = pairing Φ s α β := by
  simp [pairing]

/-- Reading a cross term from the other side. -/
theorem crossTerm_flip (c d : Fin (4 * k) × Fin (4 * k)) :
    crossTerm Φ.flip sᶜ (mirror c) (mirror d) = crossTerm Φ s c d := by
  simp [crossTerm, pairing_flip]

variable (hW : ∀ p, W.matching p.rev = Z.matching p)

include hW in
/-- Sets of chords that need one pair occupied on both sides pair to zero. -/
theorem pairing_eq_zero {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))}
    {c d : Fin (4 * k) × Fin (4 * k)} (hc : c ∈ ρ) (hd : mirror d ∈ σ)
    (h : Z.matching c.1 = Z.matching d.2) :
    pairing Φ s (chordElement Z ρ) (chordElement W σ) = 0 := by
  by_cases hs : Z.matching c.1 ∈ s
  · rw [pairing, idempotent_mul_eq_zero hd (by simp [mirror, hW, ← h, hs]), map_zero]
  · rw [pairing, idempotent_mul_eq_zero hc hs, map_zero, LinearMap.zero_apply]

include hW in
/-- An abutting pair gives a term of the differential of the second factor. -/
theorem crossTerm_abutting {i m j : Fin (4 * k)} (him : i < m) (hmj : m < j) :
    crossTerm Φ s (i, m) (m, j) =
      pairing Φ s (chordElement Z {(i, j)})
        (chordElement W {(j.rev, m.rev), (m.rev, i.rev)}) := by
  have hne : i.rev ≠ j.rev := fun e => (him.trans hmj).ne (Fin.rev_injective e)
  rw [crossTerm, chordElement_mul_chordElement (σ := mirror (i, m)) (τ := mirror (m, j)) hne]
  by_cases hij : Z.matching i = Z.matching j
  · rw [if_neg fun h => h.2.1 (by simp [mirror, hW, hij]),
      pairing_eq_zero Φ s hW (c := (i, j)) (d := (m, j)) (mem_singleton_self _) (by simp [mirror])
        hij]
    simp [pairing]
  rw [if_pos ⟨fun e => hmj.ne (Fin.rev_injective e), by simpa [mirror, hW] using hij,
    fun h => absurd h.1 (not_lt.2 (Fin.rev_le_rev.2 hmj.le))⟩]
  simp only [mirror]
  rw [Finset.pair_comm]
  by_cases hm : Z.matching m ∈ s
  · rw [pairing, pairing, idempotent_mul_eq_zero (c := (m.rev, i.rev)) (by simp)
      (by simp [hW, hm]), map_zero, map_zero]
  · rw [pairing, pairing, idempotent_mul_abutting him hmj hm]

include hW in
open Classical in
/-- Chords that do not abut pair to a symmetric expression. -/
theorem crossTerm_apart {c d : Fin (4 * k) × Fin (4 * k)} (h₁ : c.2 ≠ d.1) (h₂ : d.2 ≠ c.1) :
    crossTerm Φ s c d =
      if c.1 ≠ d.1 ∧ c.2 ≠ d.2 ∧ Z.matching c.2 ≠ Z.matching d.1 ∧
          Z.matching d.2 ≠ Z.matching c.1 ∧ ¬ DoubleCrosses c d ∧ ¬ DoubleCrosses d c then
        pairing Φ s (chordElement Z {c, d}) (chordElement W {mirror c, mirror d})
      else 0 := by
  have hcross : DoubleCrosses (mirror c) (mirror d) ↔ DoubleCrosses d c := by
    simp only [DoubleCrosses, mirror, Fin.rev_lt_rev]
    tauto
  have hne : (mirror c).2 ≠ (mirror d).1 := fun e => h₂ (Fin.rev_injective e).symm
  rw [crossTerm, chordElement_mul_chordElement h₁, chordElement_mul_chordElement hne]
  simp only [hcross]
  simp only [mirror, hW, ne_eq, Fin.rev_inj]
  split_ifs <;> first | rfl | (simp [pairing]; done) | (exfalso; tauto)

include hW in
/-- The abutting pairs give the differential of the second factor. -/
theorem sum_abutting :
    ∑ q ∈ (rising k ×ˢ rising k).filter (fun q => q.1.2 = q.2.1), crossTerm Φ s q.1 q.2 =
      ∑ c ∈ rising k,
        pairing Φ s (chordElement Z {c}) (differential (chordElement W {mirror c})) := by
  classical
  have hsplit : ∀ c ∈ rising k,
      pairing Φ s (chordElement Z {c}) (differential (chordElement W {mirror c})) =
        ∑ m ∈ univ.filter (fun m => c.1 < m ∧ m < c.2), crossTerm Φ s (c.1, m) (m, c.2) := by
    intro c hc
    rw [differential_chordElement (mirror c) (Fin.rev_lt_rev.2 (mem_rising.1 hc)), pairing,
      Finset.mul_sum, map_sum]
    refine Finset.sum_nbij' Fin.rev Fin.rev ?_ ?_ (fun p _ => Fin.rev_rev p)
      (fun p _ => Fin.rev_rev p) ?_
    · intro p hp
      obtain ⟨-, h₁, h₂⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨mem_univ _, Fin.lt_rev_iff.1 h₂, Fin.rev_lt_iff.1 h₁⟩
    · intro p hp
      obtain ⟨-, h₁, h₂⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨mem_univ _, Fin.rev_lt_rev.2 h₂, Fin.rev_lt_rev.2 h₁⟩
    · intro p hp
      obtain ⟨-, h₁, h₂⟩ := mem_filter.1 hp
      rw [crossTerm_abutting Φ s hW (Fin.lt_rev_iff.1 h₂) (Fin.rev_lt_iff.1 h₁)]
      simp [mirror, pairing]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun q => ⟨(q.1.1, q.2.2), q.1.2⟩)
    (fun x => ((x.1.1, x.2), (x.2, x.1.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, m⟩, ⟨m', j⟩⟩ h
    simp only [mem_filter, mem_product, mem_rising, mem_sigma, mem_univ, true_and] at h ⊢
    obtain ⟨⟨h₁, h₂⟩, rfl⟩ := h
    exact ⟨h₁.trans h₂, h₁, h₂⟩
  · rintro ⟨⟨i, j⟩, m⟩ h
    simp only [mem_filter, mem_product, mem_rising, mem_sigma, mem_univ, true_and, and_true] at h ⊢
    exact h.2
  · rintro ⟨⟨i, m⟩, ⟨m', j⟩⟩ h
    obtain rfl : m = m' := (mem_filter.1 h).2
    rfl
  · rintro ⟨⟨i, j⟩, m⟩ -
    rfl
  · rintro ⟨⟨i, m⟩, ⟨m', j⟩⟩ h
    obtain rfl : m = m' := (mem_filter.1 h).2
    rfl

include hW in
/-- **The Maurer–Cartan equation** of the rising chords and their mirror images over one set of
pairs. -/
theorem pairing_maurerCartan :
    ∑ c ∈ rising k, pairing Φ s (differential (chordElement Z {c}))
        (chordElement W {mirror c}) +
      ∑ c ∈ rising k, ∑ d ∈ rising k, crossTerm Φ s c d =
      ∑ c ∈ rising k,
        pairing Φ s (chordElement Z {c}) (differential (chordElement W {mirror c})) := by
  classical
  have h2 : ∀ r : R, r + r = 0 := fun r => by
    rw [← two_smul (ZMod 2) r, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  set F := fun q : (Fin (4 * k) × Fin (4 * k)) × (Fin (4 * k) × Fin (4 * k)) =>
    crossTerm Φ s q.1 q.2
  have hback : ∑ q ∈ (rising k ×ˢ rising k).filter (fun q => q.2.2 = q.1.1), F q =
      ∑ c ∈ rising k, pairing Φ s (differential (chordElement Z {c}))
        (chordElement W {mirror c}) := by
    have hZ : ∀ p, Z.matching p.rev = W.matching p := fun p => by
      simpa using (hW p.rev).symm
    have h := sum_abutting Φ.flip sᶜ hZ
    refine Eq.trans ?_ (h.trans ?_)
    · refine Finset.sum_nbij' (fun q => (mirror q.1, mirror q.2))
        (fun q => (mirror q.1, mirror q.2)) ?_ ?_ ?_ ?_ ?_
      · intro q hq
        obtain ⟨hq, he⟩ := mem_filter.1 hq
        obtain ⟨hc, hd⟩ := mem_product.1 hq
        exact mem_filter.2 ⟨mem_product.2 ⟨mirror_mem_rising hc, mirror_mem_rising hd⟩,
          congrArg Fin.rev he.symm⟩
      · intro q hq
        obtain ⟨hq, he⟩ := mem_filter.1 hq
        obtain ⟨hc, hd⟩ := mem_product.1 hq
        exact mem_filter.2 ⟨mem_product.2 ⟨mirror_mem_rising hc, mirror_mem_rising hd⟩,
          congrArg Fin.rev he.symm⟩
      · exact fun q _ => by simp
      · exact fun q _ => by simp
      · exact fun q _ => (crossTerm_flip Φ s q.1 q.2).symm
    · exact Finset.sum_nbij' mirror mirror (fun c hc => mirror_mem_rising hc)
        (fun c hc => mirror_mem_rising hc) (fun c _ => by simp) (fun c _ => by simp)
        fun c _ => by rw [mirror_mirror, ← pairing_flip Φ s]
  have hapart : ∑ q ∈ (rising k ×ˢ rising k).filter (fun q => q.1.2 ≠ q.2.1 ∧ q.2.2 ≠ q.1.1),
      F q = 0 := by
    refine Finset.sum_involution (fun q _ => (q.2, q.1)) ?_ ?_ ?_ fun _ _ => rfl
    · rintro ⟨c, d⟩ h
      obtain ⟨-, h₁, h₂⟩ := mem_filter.1 h
      simp only [F, crossTerm_apart Φ s hW h₁ h₂, crossTerm_apart Φ s hW h₂ h₁,
        Finset.pair_comm d c, Finset.pair_comm (mirror d) (mirror c)]
      refine (congrArg (_ + ·) (if_congr ?_ rfl rfl)).trans (h2 _)
      exact ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a.symm, b.symm, d, c, f, e⟩,
        fun ⟨a, b, c, d, e, f⟩ => ⟨a.symm, b.symm, d, c, f, e⟩⟩
    · rintro ⟨c, d⟩ h hne e
      obtain ⟨-, h₁, h₂⟩ := mem_filter.1 h
      obtain rfl : d = c := congrArg Prod.fst e
      exact hne ((crossTerm_apart Φ s hW h₁ h₂).trans (if_neg fun h => h.1 rfl))
    · rintro ⟨c, d⟩ h
      obtain ⟨hP, h₁, h₂⟩ := mem_filter.1 h
      obtain ⟨hc, hd⟩ := mem_product.1 hP
      exact mem_filter.2 ⟨mem_product.2 ⟨hd, hc⟩, h₂, h₁⟩
  have hpart : ∑ q ∈ (rising k ×ˢ rising k).filter (fun q => ¬ q.1.2 = q.2.1), F q =
      ∑ q ∈ (rising k ×ˢ rising k).filter (fun q => q.2.2 = q.1.1), F q := by
    rw [← sum_filter_add_sum_filter_not ((rising k ×ˢ rising k).filter fun q => ¬ q.1.2 = q.2.1)
      (fun q => q.2.2 = q.1.1), filter_filter, filter_filter, hapart, add_zero]
    refine Finset.sum_congr (filter_congr fun q hq => and_iff_right_of_imp fun e he => ?_)
      fun _ _ => rfl
    simp only [mem_product, mem_rising] at hq
    exact absurd (hq.1.trans_le (he.le.trans hq.2.le)) (not_lt.2 e.le)
  rw [← Finset.sum_product' (rising k) (rising k),
    ← sum_filter_add_sum_filter_not (rising k ×ˢ rising k) (fun q => q.1.2 = q.2.1),
    sum_abutting Φ s hW, hpart, hback, add_left_comm, h2, add_zero]

end Pairing

/-- The mirror matching of `-Z`. -/
theorem reverse_matching_rev (Z : PointedMatchedCircle k) (p : Fin (4 * k)) :
    Z.reverse.matching p.rev = Z.matching p := by
  simp [PointedMatchedCircle.reverse]

variable (Z) in
/-- A rising chord with a set of pairs from which it leaves to a free pair. -/
abbrev Step : Type :=
  {p : (Fin (4 * k) × Fin (4 * k)) × Finset (Fin (2 * k)) //
    p.1.1 < p.1.2 ∧ Z.matching p.1.1 ∈ p.2 ∧ Z.matching p.1.2 ∉ p.2}

/-- The complement of the pairs after a step. -/
theorem compl_pairsAfter {c : Fin (4 * k) × Fin (4 * k)} {s : Finset (Fin (2 * k))}
    (h₁ : Z.matching c.1 ∈ s) (h₂ : Z.matching c.2 ∉ s) :
    (pairsAfter Z s {c})ᶜ = pairsAfter Z.reverse sᶜ {mirror c} := by
  ext i
  simp only [pairsAfter, mirror, image_singleton, reverse_matching_rev, mem_compl, mem_union,
    mem_sdiff, mem_singleton]
  grind

/-- A sum over steps as a sum over all pairs and rising chords. -/
theorem sum_steps {R : Type*} [AddCommMonoid R]
    (F : (Fin (4 * k) × Fin (4 * k)) → Finset (Fin (2 * k)) → R)
    (hF : ∀ c s, F c s ≠ 0 → Z.matching c.1 ∈ s ∧ Z.matching c.2 ∉ s) :
    ∑ p : Step Z, F p.1.1 p.1.2 = ∑ s, ∑ c ∈ rising k, F c s := by
  classical
  refine Eq.trans ?_ ((Finset.sum_filter_of_ne
    fun (x : (Fin (4 * k) × Fin (4 * k)) × Finset (Fin (2 * k))) _ hx => hF x.1 x.2 hx).trans
    (Finset.sum_product_right' (rising k) univ F))
  refine (Finset.sum_subtype _ (fun x => ?_)
    fun x : (Fin (4 * k) × Fin (4 * k)) × Finset (Fin (2 * k)) => F x.1 x.2).symm
  simp [mem_rising]

/-- Where a product of the elements of a chord and of its mirror image is not zero the chord
leaves to a free pair. -/
theorem leaves_of_ne_zero {s : Finset (Fin (2 * k))} {c : Fin (4 * k) × Fin (4 * k)}
    (hl : idempotent Z s * chordElement Z {c} ≠ 0)
    (hr : idempotent Z.reverse sᶜ * chordElement Z.reverse {mirror c} ≠ 0) :
    Z.matching c.1 ∈ s ∧ Z.matching c.2 ∉ s := by
  refine ⟨not_not.1 fun h => hl (idempotent_mul_eq_zero (mem_singleton_self _) h), fun h => hr ?_⟩
  exact idempotent_mul_eq_zero (mem_singleton_self _) (by simp [mirror, reverse_matching_rev, h])

variable (Z) in
/-- The twist data of the steps. -/
@[reducible]
noncomputable def chordSteps : TwistData (borderedDGA Z) (borderedDGA Z.reverse) where
  Index := Step Z
  left p := idempotent Z p.1.2 * chordElement Z {p.1.1}
  right p := idempotent Z.reverse p.1.2ᶜ * chordElement Z.reverse {mirror p.1.1}
  tgt p := pairsAfter Z p.1.2 {p.1.1}
  σ s := sᶜ
  left_tgt _ := idempotent_mul_singleton_mul _ _
  right_tgt p := by
    simp only [borderedDGA, compl_pairsAfter p.2.2.1 p.2.2.2]
    exact idempotent_mul_singleton_mul _ _
  bound := 4 * k * (4 * k) + 1
  prod_eq_zero l hl := eq_zero_of_rises hl <| rises_prod l _ fun p _ =>
    (rises_chordElement (Fin.rev_lt_rev.2 p.2.1)).idempotent_mul _
  maurerCartan Φ := by
    classical
    simp only [borderedDGA]
    have hd : ∀ {Z' : PointedMatchedCircle k} (t : Finset (Fin (2 * k))) (a : MatchedAlgebra Z'),
        differential (idempotent Z' t * a) = idempotent Z' t * differential a := fun t a => by
      rw [differential_mul, differential_idempotent, zero_mul, zero_add]
    have hone : ∀ (c : Fin (4 * k) × Fin (4 * k)) (s : Finset (Fin (2 * k)))
        (x : MatchedAlgebra Z.reverse →+ MatchedAlgebra Z.reverse)
        (y : MatchedAlgebra Z →+ MatchedAlgebra Z),
        Φ (y (idempotent Z s * chordElement Z {c}))
          (x (idempotent Z.reverse sᶜ * chordElement Z.reverse {mirror c})) ≠ 0 →
        Z.matching c.1 ∈ s ∧ Z.matching c.2 ∉ s := fun c s x y h =>
      leaves_of_ne_zero (fun e => h (by simp [e])) fun e => h (by simp [e])
    have hcross : ∀ (p : Step Z) (p' : Step Z),
        Φ (idempotent Z p.1.2 * chordElement Z {p.1.1} *
            (idempotent Z p'.1.2 * chordElement Z {p'.1.1}))
          (idempotent Z.reverse p.1.2ᶜ * chordElement Z.reverse {mirror p.1.1} *
            (idempotent Z.reverse p'.1.2ᶜ * chordElement Z.reverse {mirror p'.1.1})) =
        if pairsAfter Z p.1.2 {p.1.1} = p'.1.2 then crossTerm Φ p.1.2 p.1.1 p'.1.1 else 0 := by
      intro p p'
      rw [← mul_assoc (idempotent Z p.1.2 * chordElement Z {p.1.1}) (idempotent Z p'.1.2),
        idempotent_mul_chordElement_mul_idempotent]
      by_cases h : pairsAfter Z p.1.2 {p.1.1} = p'.1.2
      · rw [if_pos h, if_pos h, ← h, compl_pairsAfter p.2.2.1 p.2.2.2,
          ← mul_assoc (idempotent Z.reverse p.1.2ᶜ * chordElement Z.reverse _),
          idempotent_mul_singleton_mul, crossTerm, pairing, mul_assoc, mul_assoc]
      · simp [if_neg h]
    have hinner : ∀ p : Step Z,
        ∑ p' : Step Z,
          (if pairsAfter Z p.1.2 {p.1.1} = p'.1.2 then crossTerm Φ p.1.2 p.1.1 p'.1.1 else 0) =
          ∑ d ∈ rising k, crossTerm Φ p.1.2 p.1.1 d := by
      intro p
      rw [sum_steps (fun d u =>
        if pairsAfter Z p.1.2 {p.1.1} = u then crossTerm Φ p.1.2 p.1.1 d else 0)]
      · rw [Finset.sum_comm]
        simp
      · intro d u hne
        obtain ⟨rfl, hne⟩ := ite_ne_right_iff.1 hne
        refine hone d _ (AddMonoidHom.mulLeft (idempotent Z.reverse p.1.2ᶜ *
          chordElement Z.reverse {mirror p.1.1})) (AddMonoidHom.mulLeft
          (idempotent Z p.1.2 * chordElement Z {p.1.1})) fun e => hne (Eq.trans ?_ e)
        simp only [AddMonoidHom.coe_mulLeft, ← mul_assoc]
        rw [idempotent_mul_singleton_mul, compl_pairsAfter p.2.2.1 p.2.2.2,
          idempotent_mul_singleton_mul, crossTerm, pairing, mul_assoc, mul_assoc]
        exact if_pos trivial
    simp only [hcross, hinner, hd]
    rw [sum_steps (fun c s => Φ (idempotent Z s * differential (chordElement Z {c}))
        (idempotent Z.reverse sᶜ * chordElement Z.reverse {mirror c})),
      sum_steps (fun c s => ∑ d ∈ rising k, crossTerm Φ s c d),
      sum_steps (fun c s => Φ (idempotent Z s * chordElement Z {c})
        (idempotent Z.reverse sᶜ * differential (chordElement Z.reverse {mirror c}))),
      ← Finset.sum_add_distrib]
    · exact Finset.sum_congr rfl fun s _ =>
        pairing_maurerCartan Φ s (reverse_matching_rev Z)
    · intro c s h
      exact hone c s (differential : _ →ₗ[ZMod 2] _).toAddMonoidHom (AddMonoidHom.id _)
        (by simpa [hd] using h)
    · intro c s h
      obtain ⟨d, -, hd'⟩ := exists_ne_zero_of_sum_ne_zero h
      exact hone c s (AddMonoidHom.mulRight (chordElement Z.reverse {mirror d}))
        (AddMonoidHom.mulRight (chordElement Z {d}))
        (by simpa [crossTerm, pairing, mul_assoc] using hd')
    · intro c s h
      exact hone c s (AddMonoidHom.id _) (differential : _ →ₗ[ZMod 2] _).toAddMonoidHom
        (by simpa [hd] using h)

end FloerTheory.BorderedTwist
