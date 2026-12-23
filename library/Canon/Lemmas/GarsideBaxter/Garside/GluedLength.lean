import Canon.Lemmas.GarsideBaxter.Garside.GluedGerm
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The completed germ

The glued product of a horizontal splitting is a germ. Its length is `k` times the old one on the
old elements, `k` the number of components; on a new element each component of degree one counts
for the complement of the component in the longest element of that component, plus the excess of
the top over the longest horizontal element.

* `GarsideBaxter.PreGerm.Horizontal.gluedLen`: the length.
* `GarsideBaxter.PreGerm.Horizontal.gluedPreGerm`: the completed germ.
* `GarsideBaxter.PreGerm.Horizontal.gluedGerm`: the completed Garside germ, given meets.
-/

namespace GarsideBaxter

namespace PreGerm

namespace Horizontal

variable {P : Type*} {G : PreGerm P} {ι : Type*} (H : G.Horizontal ι)

/-- The largest length in a component. -/
noncomputable def maxLen (i : ι) : ℕ := sSup ((fun a => G.len (H.comp i a)) '' H.carrier)

/-- The lengths in a component are bounded. -/
theorem bddAbove_len_comp (i : ι) : BddAbove ((fun a => G.len (H.comp i a)) '' H.carrier) :=
  ⟨G.len G.top, by rintro _ ⟨a, -, rfl⟩; exact (G.pre_top _).len_le⟩

variable [Fintype ι]

/-- The weight of the degree of a component. -/
noncomputable def excess : ℕ := G.len G.top - ∑ i, H.maxLen i

/-- The weight of one component of a factored element. -/
noncomputable def coordLen (i : ι) (x : Bool × P) : ℕ :=
  if x.1 then Fintype.card ι * H.maxLen i + H.excess - Fintype.card ι * G.len x.2
  else Fintype.card ι * G.len x.2

/-- The weight of a factored element. -/
noncomputable def factorLen (f : H.Factor) : ℕ := ∑ i, H.coordLen i (H.coord i f)

/-- The length of the completed germ. -/
noncomputable def gluedLen : H.Glued → ℕ :=
  Sum.elim (fun x => Fintype.card ι * G.len x) fun f => H.factorLen f.1

variable {H}

omit [Fintype ι] in
/-- The length in a component is at most the largest one. -/
theorem Fixed.len_le_maxLen {i : ι} {a : P} (ha : H.Fixed i a) : G.len a ≤ H.maxLen i :=
  le_csSup (H.bddAbove_len_comp i) ⟨a, ha.1, congrArg G.len ha.2⟩

/-- The longest horizontal element is shorter than the top. -/
theorem sum_maxLen_lt : ∑ i, H.maxLen i < G.len G.top := by
  have h : ∀ i, ∃ a ∈ H.carrier, G.len (H.comp i a) = H.maxLen i := fun i =>
    Nat.sSup_mem ⟨_, Set.mem_image_of_mem _ H.one_mem⟩ (H.bddAbove_len_comp i)
  choose m hm hlen using h
  obtain ⟨a, ha, hcomp⟩ := H.combine (fun i => H.comp i (m i)) fun i => fixed_comp i (hm i)
  have h1 : G.len a = ∑ i, H.maxLen i := (len_eq_sum ha).trans
    (Finset.sum_congr rfl fun i _ => by rw [hcomp i, hlen i])
  have h2 := G.len_add (G.mul_rc a)
  have h3 : G.len (G.rc a) ≠ 0 := fun h0 => H.rc_not_mem ha (G.eq_one h0 ▸ H.one_mem)
  omega

/-- The excess is positive. -/
theorem excess_pos : 0 < H.excess := by
  have := sum_maxLen_lt (H := H)
  rw [excess]
  omega

/-- A complement weighs what its component lacks. -/
theorem coordLen_true_add {i : ι} {a : P} (ha : H.Fixed i a) :
    H.coordLen i (true, a) + Fintype.card ι * G.len a =
      Fintype.card ι * H.maxLen i + H.excess := by
  have := Nat.mul_le_mul_left (Fintype.card ι) ha.len_le_maxLen
  simp only [coordLen, if_true]
  omega

variable [Nonempty ι]

/-- The length of a factored element. -/
theorem gluedLen_ofFactor (f : H.Factor) : H.gluedLen (H.ofFactor f) = H.factorLen f := by
  by_cases hd : IsDiag f
  · have hf : H.ofFactor f = Sum.inl (H.diagValue f) := by rw [ofFactor, dif_pos hd]
    rw [hf]
    obtain ⟨σ, a⟩ := f
    obtain ⟨hσ, ha⟩ | ⟨hσ, ha⟩ := ofFactor_eq_inl.1 hf <;> dsimp only at hσ ha <;> subst hσ <;>
      rw [← ha] <;> simp only [gluedLen, Sum.elim_inl, factorLen, coord]
    · simp only [coordLen, Bool.false_eq_true, if_false, ← Finset.mul_sum, ← len_eq_sum a.2]
    · have h1 : ∑ i, (H.coordLen i (true, H.comp i a) + Fintype.card ι * G.len (H.comp i a)) =
          ∑ i, (Fintype.card ι * H.maxLen i + H.excess) :=
        Finset.sum_congr rfl fun i _ => coordLen_true_add (fixed_comp i a.2)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, ← len_eq_sum a.2, ← Nat.mul_add,
        excess] at h1
      rw [Nat.add_sub_cancel' sum_maxLen_lt.le, G.len_add (G.lc_mul a)] at h1
      rw [Nat.mul_add] at h1
      omega
  · rw [ofFactor_of_not_isDiag hd, gluedLen, Sum.elim_inr]

omit [Nonempty ι] in
/-- The weight of a factored product. -/
theorem factorLen_add {f g h : H.Factor} (e : H.FMul f g h) :
    H.factorLen h = H.factorLen f + H.factorLen g := by
  rw [factorLen, factorLen, factorLen, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha := fixed_coord i f
  have hb := fixed_coord i g
  have hc := fixed_coord i h
  have e := e i
  revert ha hb hc e
  obtain ⟨_ | _, a⟩ := H.coord i f <;> obtain ⟨_ | _, b⟩ := H.coord i g <;>
    obtain ⟨d, c⟩ := H.coord i h <;> intro ha hb hc e <;> simp only [DMul] at e <;>
    obtain ⟨rfl, e⟩ := e <;> have hl := G.len_add e <;> (try simp only [len_conj] at hl) <;>
    have := congrArg (Fintype.card ι * ·) hl <;> simp only [Nat.mul_add] at this
  · simp only [coordLen, Bool.false_eq_true, if_false]
    exact this
  · have h1 := coordLen_true_add hb
    have h2 := coordLen_true_add hc
    simp only [coordLen, Bool.false_eq_true, if_false, if_true] at h1 h2 ⊢
    omega
  · have h1 := coordLen_true_add ha
    have h2 := coordLen_true_add hc
    simp only [coordLen, Bool.false_eq_true, if_false, if_true] at h1 h2 ⊢
    omega

omit [Fintype ι] in
/-- A quotient of factored elements on the left is factored. -/
theorem gluedMul_ofFactor_ofFactor_right_iff {f h : H.Factor} {q : H.Glued} :
    H.GluedMul (H.ofFactor f) q (H.ofFactor h) ↔ ∃ g, q = H.ofFactor g ∧ H.FMul f g h := by
  constructor
  · rintro (⟨a, b, c, hf, rfl, hh, e⟩ | ⟨f', g, h', hf, rfl, hh, e⟩)
    · have hb : b ∈ H.carrier ∨ G.rc b ∈ H.carrier := by
        obtain ha | ha := inl_mem_range_ofFactor.1 ⟨f, hf⟩
        · obtain hc | hc := inl_mem_range_ofFactor.1 ⟨h, hh⟩
          · exact Or.inl (H.right_mem e hc)
          · exact Or.inr (H.mul_mem (rc_mul_conj e).2 hc (H.conj_mem_iff.2 ha))
        · exact Or.inl (mem_carrier_of_isMul ha e).1
      obtain ⟨g, hg⟩ := inl_mem_range_ofFactor.2 hb
      obtain ⟨h', hh', e'⟩ := fMul_of_isMul e hf hg
      obtain rfl := ofFactor_injective (hh'.trans hh.symm)
      exact ⟨g, hg.symm, e'⟩
    · obtain rfl := ofFactor_injective hf
      obtain rfl := ofFactor_injective hh
      exact ⟨g, rfl, e⟩
  · rintro ⟨g, rfl, e⟩
    exact gluedMul_of_fMul e

omit [Fintype ι] in
/-- A quotient of factored elements on the right is factored. -/
theorem gluedMul_ofFactor_right_iff {g h : H.Factor} {p : H.Glued} :
    H.GluedMul p (H.ofFactor g) (H.ofFactor h) ↔ ∃ f, p = H.ofFactor f ∧ H.FMul f g h := by
  constructor
  · rintro (⟨a, b, c, rfl, hg, hh, e⟩ | ⟨f, g', h', rfl, hg, hh, e⟩)
    · have ha : a ∈ H.carrier ∨ G.rc a ∈ H.carrier := by
        obtain hb | hb := inl_mem_range_ofFactor.1 ⟨g, hg⟩
        · obtain hc | hc := inl_mem_range_ofFactor.1 ⟨h, hh⟩
          · exact Or.inl (H.left_mem e hc)
          · exact Or.inr (H.mul_mem (rc_mul_conj e).1 hb hc)
        · exact Or.inl (mem_carrier_of_isMul' hb e).1
      obtain ⟨f, hf⟩ := inl_mem_range_ofFactor.2 ha
      obtain ⟨h', hh', e'⟩ := fMul_of_isMul e hf hg
      obtain rfl := ofFactor_injective (hh'.trans hh.symm)
      exact ⟨f, hf.symm, e'⟩
    · obtain rfl := ofFactor_injective hg
      obtain rfl := ofFactor_injective hh
      exact ⟨f, rfl, e⟩
  · rintro ⟨f, rfl, e⟩
    exact gluedMul_of_fMul e

omit [Fintype ι] [Nonempty ι] in
/-- A new element is a factored one. -/
theorem inr_eq_ofFactor (f : {f : H.Factor // ¬IsDiag f}) :
    (Sum.inr f : H.Glued) = H.ofFactor f.1 :=
  (ofFactor_of_not_isDiag f.2).symm

omit [Fintype ι] [Nonempty ι] in
/-- The left complement of the identity is the top. -/
theorem lc_one : G.lc G.one = G.top := lc_eq (G.isMul_one _)

omit [Fintype ι] [Nonempty ι] in
/-- The conjugate of the identity is the identity. -/
theorem conj_one : G.conj G.one = G.one := G.eq_one (by rw [len_conj, len_one])

variable (H) in
/-- The completed germ. -/
noncomputable def gluedPreGerm : PreGerm H.Glued where
  one := Sum.inl G.one
  top := Sum.inl G.top
  len := H.gluedLen
  IsMul := H.GluedMul
  unique := by
    rintro p q r r' (⟨a, b, c, rfl, rfl, rfl, e⟩ | ⟨f, g, h, rfl, rfl, rfl, e⟩) h'
    · obtain ⟨c', rfl, e'⟩ := gluedMul_inl_iff.1 h'
      rw [G.unique e e']
    · obtain ⟨h₂, rfl, e'⟩ := gluedMul_ofFactor_iff.1 h'
      rw [FMul.unique e e']
  cancel_left := by
    rintro p q q' r (⟨a, b, c, rfl, rfl, rfl, e⟩ | ⟨f, g, h, rfl, rfl, rfl, e⟩) h'
    · obtain ⟨b', rfl, e'⟩ := gluedMul_inl_inl_right_iff.1 h'
      rw [G.cancel_left e e']
    · obtain ⟨g₂, rfl, e'⟩ := gluedMul_ofFactor_ofFactor_right_iff.1 h'
      rw [FMul.cancel_left e e']
  cancel_right := by
    rintro p p' q r (⟨a, b, c, rfl, rfl, rfl, e⟩ | ⟨f, g, h, rfl, rfl, rfl, e⟩) h'
    · obtain ⟨a', rfl, e'⟩ := gluedMul_inl_right_iff.1 h'
      rw [G.cancel_right e e']
    · obtain ⟨f₂, rfl, e'⟩ := gluedMul_ofFactor_right_iff.1 h'
      rw [FMul.cancel_right e e']
  one_isMul := by
    rintro (x | f)
    · exact gluedMul_inl_iff.2 ⟨x, rfl, G.one_isMul x⟩
    · rw [inr_eq_ofFactor, ← ofFactor_false ⟨G.one, H.one_mem⟩]
      refine gluedMul_of_fMul fun i => ?_
      simp only [coord, comp_one]
      cases f.1.1 i <;> simp only [DMul, true_and]
      · exact G.one_isMul _
      · rw [conj_one]; exact G.isMul_one _
  isMul_one := by
    rintro (x | f)
    · exact gluedMul_inl_iff.2 ⟨x, rfl, G.isMul_one x⟩
    · rw [inr_eq_ofFactor, ← ofFactor_false ⟨G.one, H.one_mem⟩]
      refine gluedMul_of_fMul fun i => ?_
      simp only [coord, comp_one]
      cases f.1.1 i <;> simp only [DMul, true_and]
      · exact G.isMul_one _
      · exact G.one_isMul _
  assoc := gluedMul_assoc
  len_add := by
    rintro p q r (⟨a, b, c, rfl, rfl, rfl, e⟩ | ⟨f, g, h, rfl, rfl, rfl, e⟩)
    · simp [gluedLen, G.len_add e, Nat.mul_add]
    · simp [gluedLen_ofFactor, factorLen_add e]
  eq_one := by
    rintro (x | f) h
    · have hk : 0 < Fintype.card ι := Fintype.card_pos
      simp only [gluedLen, Sum.elim_inl, Nat.mul_eq_zero] at h
      rw [G.eq_one (a := x) (h.resolve_left hk.ne')]
    · refine absurd (fun i j => ?_) f.2
      simp only [gluedLen, Sum.elim_inr, factorLen, Finset.sum_eq_zero_iff, Finset.mem_univ,
        true_implies] at h
      have hdeg : ∀ i, f.1.1 i = false := fun i => by
        by_contra hi
        have hi' : f.1.1 i = true := by simpa using hi
        have h1 := coordLen_true_add (fixed_coord i f.1)
        have h2 := excess_pos (H := H)
        have h3 := Nat.mul_le_mul_left (Fintype.card ι) (fixed_coord i f.1).len_le_maxLen
        have h4 := h i
        simp only [coord, hi'] at h1 h3 h4
        omega
      rw [hdeg i, hdeg j]
  exists_rc := by
    rintro (x | f)
    · exact ⟨Sum.inl (G.rc x), gluedMul_inl_iff.2 ⟨G.top, rfl, G.mul_rc x⟩⟩
    · obtain ⟨g, hg⟩ := exists_coord (fun i => (!f.1.1 i,
        if f.1.1 i then (H.coord i f.1).2 else G.conj (H.coord i f.1).2)) fun i => by
          by_cases hi : f.1.1 i = true <;> simp only [hi, if_true, Bool.false_eq_true, if_false]
          · exact fixed_coord i f.1
          · exact (fixed_coord i f.1).conj
      refine ⟨H.ofFactor g, ?_⟩
      rw [inr_eq_ofFactor, ← lc_one, ← ofFactor_true ⟨G.one, H.one_mem⟩]
      refine gluedMul_of_fMul fun i => ?_
      rw [hg i]
      simp only [coord, comp_one]
      cases f.1.1 i <;> simp only [DMul, Bool.not_false, Bool.not_true, true_and,
        Bool.false_eq_true, if_false, if_true]
      · exact G.one_isMul _
      · exact G.isMul_one _
  exists_lc := by
    rintro (x | f)
    · exact ⟨Sum.inl (G.lc x), gluedMul_inl_iff.2 ⟨G.top, rfl, G.lc_mul x⟩⟩
    · obtain ⟨g, hg⟩ := exists_coord (fun i => (!f.1.1 i,
        if f.1.1 i then G.lc (G.lc (H.coord i f.1).2) else (H.coord i f.1).2)) fun i => by
          by_cases hi : f.1.1 i = true <;> simp only [hi, if_true, Bool.false_eq_true, if_false]
          · exact (fixed_coord i f.1).conj_symm
          · exact fixed_coord i f.1
      refine ⟨H.ofFactor g, ?_⟩
      rw [inr_eq_ofFactor, ← lc_one, ← ofFactor_true ⟨G.one, H.one_mem⟩]
      refine gluedMul_of_fMul fun i => ?_
      rw [hg i]
      simp only [coord, comp_one]
      cases f.1.1 i <;> simp only [DMul, Bool.not_false, Bool.not_true, true_and,
        Bool.false_eq_true, if_false, if_true]
      · exact G.isMul_one _
      · rw [PreGerm.conj, rc_lc, rc_lc]
        exact G.one_isMul _

variable (H) in
/-- The completed Garside germ, given greatest common left divisors in it. -/
noncomputable def gluedGerm (hmeet : ∀ p q : H.Glued, ∃ d, (∃ x, H.GluedMul d x p) ∧
    (∃ y, H.GluedMul d y q) ∧
    ∀ e, (∃ x, H.GluedMul e x p) → (∃ y, H.GluedMul e y q) → ∃ z, H.GluedMul e z d) :
    GarsideGerm H.Glued where
  toPreGerm := H.gluedPreGerm
  exists_meet := hmeet

end Horizontal

end PreGerm

end GarsideBaxter
