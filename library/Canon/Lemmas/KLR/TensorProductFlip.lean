import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# The reflection of Stendhal diagrams about a horizontal axis

The reflection of a Stendhal diagram about a horizontal axis is again a Stendhal diagram, and
reflection reverses products. This file proves that the defining relations of `T̃^λ` are
symmetric under the reflection, which gives the antiinvolution `flip` of `T̃^λ` and of `T^λ`:
it fixes the idempotents `e(s)` and the dots, sends the crossing of two black strands from `s`
to `s_a s` to the crossing from `s_a s` to `s`, and exchanges the two crossings of a black
strand with a red strand.
-/

universe u v

open MulOpposite

namespace KLR

open KLRAlgebra (Seq lo hi evalTwo divDiff)

variable {I : Type u}

namespace StendhalTriple

variable {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The transpositions of two pairs of neighbouring black strands that are far apart
commute. -/
theorem swap_swap_far {a b : Fin (Multiset.card ν - 1)} (h1 : a ≠ b) (h2 : hi a ≠ lo b)
    (h3 : hi b ≠ lo a) (s : StendhalTriple lam ν) : (s.swap b).swap a = (s.swap a).swap b := by
  have h1' : (a : ℕ) ≠ b := fun h => h1 (Fin.ext h)
  have h2' : (a : ℕ) + 1 ≠ b := fun h => h2 (Fin.ext h)
  have h3' : (b : ℕ) + 1 ≠ a := fun h => h3 (Fin.ext h)
  rcases Nat.lt_or_ge ((a : ℕ) + 1) b with h | h
  · exact ext (Seq.swap_swap_far h s.seq) rfl
  · exact ext (Seq.swap_swap_far (a := b) (b := a) (by omega) s.seq).symm rfl

/-- The braid relation for the transpositions of neighbouring black strands. -/
theorem swap_braid {a b : Fin (Multiset.card ν - 1)} (h : hi a = lo b) (s : StendhalTriple lam ν) :
    ((s.swap a).swap b).swap a = ((s.swap b).swap a).swap b :=
  ext (Seq.swap_braid (by simpa using (congrArg Fin.val h).symm) s.seq) rfl

/-- The transposition of the black strands `a` and `a + 2` fixes a triple in which they have
the same label. -/
theorem swap_swap_swap_eq_self {a b : Fin (Multiset.card ν - 1)} (h : hi a = lo b)
    {s : StendhalTriple lam ν} (hs : s.seq (lo a) = s.seq (hi b)) :
    ((s.swap a).swap b).swap a = s :=
  ext (Seq.swap_swap_swap_eq_self (by simpa using (congrArg Fin.val h).symm) hs) rfl

end StendhalTriple

namespace StendhalAlgebra

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The crossing of two black strands depends only on the triple. -/
theorem cross_cast {a : Fin (Multiset.card ν - 1)} {s s' : StendhalTriple lam ν} (e : s = s')
    (h : s.Adjacent a) : cross Q lam a s h = cross Q lam a s' (e ▸ h) := by
  subst e
  rfl

/-- The crossing of a black strand with a red strand depends only on the two triples. -/
theorem up_cast {m : Fin l} {s s' t t' : StendhalTriple lam ν} (es : s = s') (et : t = t')
    (h : s.Step m t) : up Q lam h = up Q lam (es ▸ et ▸ h : s'.Step m t') := by
  subst es et
  rfl

/-- The crossing of a black strand with a red strand depends only on the two triples. -/
theorem down_cast {m : Fin l} {s s' t t' : StendhalTriple lam ν} (es : s = s') (et : t = t')
    (h : s.Step m t) : down Q lam h = down Q lam (es ▸ et ▸ h : s'.Step m t') := by
  subst es et
  rfl

/-- The idempotent `e(s)` commutes with a dot on a strand of `s`. -/
theorem commute_idem_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    Commute (idem Q lam s) (dot Q lam a s) := by
  rw [Commute, SemiconjBy, idem_mul_dot, dot_mul_idem]

/-- Dots on two strands of one triple commute. -/
theorem commute_dot_dot (a b : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    Commute (dot Q lam a s) (dot Q lam b s) :=
  dot_mul_dot_comm Q lam a b s

/-- The reflected diagram of a generator of `T̃^λ`, as an element of the opposite algebra:
idempotents and dots are their own reflections, the reflection of the crossing of two black
strands from `s` to `s_a s` is the crossing from `s_a s` to `s`, and the two crossings of a
black strand with a red strand are reflections of each other. -/
noncomputable def flipGen : Gen lam ν → (StendhalAlgebra Q lam ν)ᵐᵒᵖ
  | Sum.inl s => op (idem Q lam s)
  | Sum.inr (Sum.inl (a, s)) => op (dot Q lam a s)
  | Sum.inr (Sum.inr (Sum.inl ⟨(a, s), h⟩)) => op (cross Q lam a (s.swap a) h)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(_, _, _), h⟩))) => op (down Q lam h)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(_, _, _), h⟩))) => op (up Q lam h)

/-- The lift of `flipGen` sends the generator of `e(s)` to `e(s)`. -/
theorem lift_flipGen_idemF (s : StendhalTriple lam ν) :
    FreeAlgebra.lift k (flipGen Q lam) (idemF s) = op (idem Q lam s) := by
  rw [idemF, FreeAlgebra.lift_ι_apply]
  rfl

/-- The lift of `flipGen` sends the generator of a dot to the dot. -/
theorem lift_flipGen_dotF (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    FreeAlgebra.lift k (flipGen Q lam) (dotF a s) = op (dot Q lam a s) := by
  rw [dotF, FreeAlgebra.lift_ι_apply]
  rfl

/-- The lift of `flipGen` sends the generator of the crossing from `s` to `s_a s` to the
crossing from `s_a s` to `s`. -/
theorem lift_flipGen_crossF (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    FreeAlgebra.lift k (flipGen Q lam) (crossF a s h) = op (cross Q lam a (s.swap a) h) := by
  rw [crossF, FreeAlgebra.lift_ι_apply]
  rfl

/-- The lift of `flipGen` sends the generator `upF h` of a step across a red strand to the
opposite crossing `down`. -/
theorem lift_flipGen_upF {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    FreeAlgebra.lift k (flipGen Q lam) (upF h) = op (down Q lam h) := by
  rw [upF, FreeAlgebra.lift_ι_apply]
  rfl

/-- The lift of `flipGen` sends the generator `downF h` of a step across a red strand to the
opposite crossing `up`. -/
theorem lift_flipGen_downF {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    FreeAlgebra.lift k (flipGen Q lam) (downF h) = op (up Q lam h) := by
  rw [downF, FreeAlgebra.lift_ι_apply]
  rfl

/-- The crossing from `s_a s` to `s` is fixed by the multiplication with `e(s)` on the left. -/
theorem idem_mul_cross_swap (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    idem Q lam s * cross Q lam a (s.swap a) h = cross Q lam a (s.swap a) h := by
  have key := idem_mul_cross Q lam a (s.swap a) h
  rwa [StendhalTriple.swap_swap] at key

/-- The lift of `flipGen` respects the relations between the idempotents `e(s)` and the other
generators. -/
theorem flipGen_idemRel ⦃p q : FreeAlgebra k (Gen lam ν)⦄ (h : IdemRel p q) :
    FreeAlgebra.lift k (flipGen Q lam) p = FreeAlgebra.lift k (flipGen Q lam) q := by
  rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, s, rfl, rfl⟩ |
    ⟨a, s, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩
  · rw [map_mul, lift_flipGen_idemF, ← op_mul, idem_mul_idem]
  · rw [map_mul, lift_flipGen_idemF, lift_flipGen_idemF, ← op_mul,
      idem_mul_idem_of_ne Q lam hst.symm, op_zero, map_zero]
  · rw [map_one, ← op_one, ← sum_idem Q lam, Finset.op_sum,
      ← finsum_eq_sum_of_fintype]
    refine ((AddMonoidHomClass.toAddMonoidHom (FreeAlgebra.lift k (flipGen Q lam))).map_finsum
      (Set.toFinite _)).trans (finsum_congr fun s => ?_)
    exact lift_flipGen_idemF Q lam s
  · rw [map_mul, map_mul, lift_flipGen_idemF, lift_flipGen_dotF, ← op_mul, ← op_mul,
      dot_mul_idem, idem_mul_dot]
  · rw [map_mul, map_mul, lift_flipGen_idemF, lift_flipGen_idemF, lift_flipGen_crossF, ← op_mul,
      ← op_mul, cross_mul_idem, idem_mul_cross_swap]
  · rw [map_mul, map_mul, lift_flipGen_idemF, lift_flipGen_idemF, lift_flipGen_upF, ← op_mul,
      ← op_mul, down_mul_idem, idem_mul_down]
  · rw [map_mul, map_mul, lift_flipGen_idemF, lift_flipGen_idemF, lift_flipGen_downF, ← op_mul,
      ← op_mul, up_mul_idem, idem_mul_up]

/-- The lift of `flipGen` respects the relations of isotopy. -/
theorem flipGen_isotopyRel ⦃p q : FreeAlgebra k (Gen lam ν)⦄ (h : IsotopyRel p q) :
    FreeAlgebra.lift k (flipGen Q lam) p = FreeAlgebra.lift k (flipGen Q lam) q := by
  rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, b, s, h, h1, h2, rfl, rfl⟩ |
    ⟨a, b, s, ha, hb, h1, h2, h3, rfl, rfl⟩ | ⟨b, m, s, t, h, rfl, rfl⟩ |
    ⟨b, m, s, t, h, rfl, rfl⟩ | ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ |
    ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩
  · rw [map_mul, map_mul, lift_flipGen_dotF, lift_flipGen_dotF, ← op_mul, ← op_mul,
      dot_mul_dot_comm]
  · rw [map_mul, map_mul, lift_flipGen_dotF, lift_flipGen_dotF, lift_flipGen_crossF, ← op_mul,
      ← op_mul]
    have key := cross_mul_dot_far Q lam (s.swap a) h h1 h2
    rw [StendhalTriple.swap_swap] at key
    rw [key]
  · rw [map_mul, map_mul, lift_flipGen_crossF, lift_flipGen_crossF, lift_flipGen_crossF,
      lift_flipGen_crossF, ← op_mul, ← op_mul]
    have key := cross_mul_cross_far Q lam ((s.swap a).swap b) ha hb h1 h2 h3
    rw [cross_cast Q lam (StendhalTriple.swap_swap b (s.swap a)),
      cross_cast Q lam (a := b)
        ((congrArg (fun x : StendhalTriple lam ν => x.swap a)
          (StendhalTriple.swap_swap_far h1 h2 h3 s).symm).trans
            (StendhalTriple.swap_swap a (s.swap b))),
      cross_cast Q lam (a := a) (StendhalTriple.swap_swap_far h1 h2 h3 s).symm] at key
    exact congrArg op key.symm
  · rw [map_mul, map_mul, lift_flipGen_dotF, lift_flipGen_dotF, lift_flipGen_upF, ← op_mul,
      ← op_mul, down_mul_dot]
  · rw [map_mul, map_mul, lift_flipGen_dotF, lift_flipGen_dotF, lift_flipGen_downF, ← op_mul,
      ← op_mul, up_mul_dot]
  · rw [map_mul, map_mul, lift_flipGen_crossF, lift_flipGen_crossF, lift_flipGen_upF,
      lift_flipGen_upF, ← op_mul, ← op_mul]
    have key := cross_mul_down Q lam a h' hs ht
    rw [down_cast Q lam (StendhalTriple.swap_swap a s) (StendhalTriple.swap_swap a t)] at key
    exact congrArg op key.symm
  · rw [map_mul, map_mul, lift_flipGen_crossF, lift_flipGen_crossF, lift_flipGen_downF,
      lift_flipGen_downF, ← op_mul, ← op_mul]
    have key := cross_mul_up Q lam a h' hs ht
    rw [up_cast Q lam (StendhalTriple.swap_swap a s) (StendhalTriple.swap_swap a t)] at key
    exact congrArg op key.symm
  · rw [map_mul, map_mul, lift_flipGen_upF, lift_flipGen_upF, lift_flipGen_upF,
      lift_flipGen_upF, ← op_mul, ← op_mul, down_mul_down_comm Q lam h1 h2 h1' h2' hm]
  · rw [map_mul, map_mul, lift_flipGen_downF, lift_flipGen_downF, lift_flipGen_downF,
      lift_flipGen_downF, ← op_mul, ← op_mul, up_mul_up_comm Q lam h1 h2 h1' h2' hm]
  · rw [map_mul, map_mul, lift_flipGen_downF, lift_flipGen_downF, lift_flipGen_upF,
      lift_flipGen_upF, ← op_mul, ← op_mul, down_mul_up_comm Q lam h2 h1 h2' h1' hm.symm]

/-- The braid relation at the triple `s' = s_a s_b s_a s`, read from the top. -/
theorem braid_flip_aux {a b : Fin (Multiset.card ν - 1)} {s s' s'' : StendhalTriple lam ν}
    (ha : s.Adjacent a) (hb : s.Adjacent b) (ha' : s'.Adjacent a) (hb' : s'.Adjacent b)
    (hb'' : s''.Adjacent b) (e1 : s'.swap a = (s.swap a).swap b)
    (e3 : s'.swap b = (s.swap b).swap a) (e5 : s' = s'') (R : StendhalAlgebra Q lam ν)
    (key : cross Q lam a ((s'.swap a).swap b) ha' * cross Q lam b (s'.swap a) hb' *
        cross Q lam a s' ha' =
      cross Q lam b ((s'.swap b).swap a) hb' * cross Q lam a (s'.swap b) ha' *
        cross Q lam b s' hb' + R) :
    cross Q lam a (s.swap a) ha * (cross Q lam b ((s.swap a).swap b) hb * cross Q lam a s' ha') =
      cross Q lam b (s.swap b) hb *
        (cross Q lam a ((s.swap b).swap a) ha * cross Q lam b s'' hb'') + R := by
  subst e5
  have e2 : (s'.swap a).swap b = s.swap a := by rw [e1, StendhalTriple.swap_swap]
  have e4 : (s'.swap b).swap a = s.swap b := by rw [e3, StendhalTriple.swap_swap]
  rw [cross_cast Q lam (a := a) e2, cross_cast Q lam (a := b) e1, cross_cast Q lam (a := b) e4,
    cross_cast Q lam (a := a) e3] at key
  rw [← mul_assoc, ← mul_assoc]
  exact key

/-- The lift of `flipGen` respects the relations of the Khovanov–Lauda–Rouquier algebra
between black strands. -/
theorem flipGen_blackRel ⦃p q : FreeAlgebra k (Gen lam ν)⦄ (h : BlackRel Q p q) :
    FreeAlgebra.lift k (flipGen Q lam) p = FreeAlgebra.lift k (flipGen Q lam) q := by
  rcases h with ⟨a, s, h, hne, rfl, rfl⟩ | ⟨a, s, h, hne, rfl, rfl⟩ | ⟨a, s, h, heq, rfl, rfl⟩ |
    ⟨a, s, h, heq, rfl, rfl⟩ | ⟨a, s, h, heq, rfl, rfl⟩ | ⟨a, s, h, hne, rfl, rfl⟩ |
    ⟨a, b, s, ha, hb, hab, hc, rfl, rfl⟩ | ⟨a, b, s, ha, hb, hab, hc1, hc2, rfl, rfl⟩
  · rw [map_mul, map_mul, lift_flipGen_dotF, lift_flipGen_dotF, lift_flipGen_crossF, ← op_mul,
      ← op_mul]
    have hne' : (s.swap a).seq (lo a) ≠ (s.swap a).seq (hi a) := by
      rw [StendhalTriple.swap_seq, Seq.swap_apply_lo, Seq.swap_apply_hi]
      exact hne.symm
    have key := cross_mul_dot_hi_of_ne Q lam (s := s.swap a) h hne'
    rw [StendhalTriple.swap_swap] at key
    rw [key]
  · rw [map_mul, map_mul, lift_flipGen_dotF, lift_flipGen_dotF, lift_flipGen_crossF, ← op_mul,
      ← op_mul]
    have hne' : (s.swap a).seq (lo a) ≠ (s.swap a).seq (hi a) := by
      rw [StendhalTriple.swap_seq, Seq.swap_apply_lo, Seq.swap_apply_hi]
      exact hne.symm
    have key := cross_mul_dot_lo_of_ne Q lam (s := s.swap a) h hne'
    rw [StendhalTriple.swap_swap] at key
    rw [key]
  · rw [map_mul, map_add, map_mul, lift_flipGen_dotF, lift_flipGen_dotF, lift_flipGen_crossF,
      lift_flipGen_idemF, ← op_mul, ← op_mul, ← op_add,
      cross_cast Q lam (StendhalTriple.swap_eq_self heq), cross_mul_dot_hi_of_eq Q lam h heq]
  · rw [map_mul, map_add, map_mul, lift_flipGen_dotF, lift_flipGen_dotF, lift_flipGen_crossF,
      lift_flipGen_idemF, ← op_mul, ← op_mul, ← op_add,
      cross_cast Q lam (StendhalTriple.swap_eq_self heq), cross_mul_dot_lo_of_eq Q lam h heq]
  · rw [map_mul, lift_flipGen_crossF, lift_flipGen_crossF, ← op_mul, map_zero,
      cross_cast Q lam (StendhalTriple.swap_swap a s), cross_mul_cross_of_eq Q lam h heq, op_zero]
  · rw [map_mul, lift_flipGen_crossF, lift_flipGen_crossF, ← op_mul,
      cross_cast Q lam (StendhalTriple.swap_swap a s), cross_mul_cross_of_ne Q lam h hne,
      KLRAlgebra.map_evalTwo, lift_flipGen_idemF, lift_flipGen_dotF, lift_flipGen_dotF,
      KLRAlgebra.evalTwo_op _ (commute_idem_dot Q lam _ s) (commute_idem_dot Q lam _ s)
        (commute_dot_dot Q lam _ _ s)]
  · rw [map_mul, map_mul, map_mul, map_mul, lift_flipGen_crossF, lift_flipGen_crossF,
      lift_flipGen_crossF, lift_flipGen_crossF, lift_flipGen_crossF, lift_flipGen_crossF,
      ← op_mul, ← op_mul, ← op_mul, ← op_mul]
    have hab' : (b : ℕ) = a + 1 := by simpa using (congrArg Fin.val hab).symm
    have hlo : (((s.swap a).swap b).swap a).seq (lo a) = s.seq (hi b) := by
      show ((s.seq.swap a).swap b).swap a (lo a) = _
      rw [Seq.swap_swap_swap_apply hab', Equiv.swap_apply_left]
    have hhi : (((s.swap a).swap b).swap a).seq (hi b) = s.seq (lo a) := by
      show ((s.seq.swap a).swap b).swap a (hi b) = _
      rw [Seq.swap_swap_swap_apply hab', Equiv.swap_apply_right]
    have hmid : (((s.swap a).swap b).swap a).seq (hi a) = s.seq (hi a) := by
      show ((s.seq.swap a).swap b).swap a (hi a) = _
      rw [Seq.swap_swap_swap_apply hab', Equiv.swap_apply_of_ne_of_ne
        (KLRAlgebra.lo_ne_hi a).symm (fun h => by
          have := congrArg Fin.val h
          simp only [KLRAlgebra.hi_val] at this
          omega)]
    have key := braid Q lam (((s.swap a).swap b).swap a) ha hb hab (by
      rw [hlo, hhi, hmid]
      exact fun h => hc ⟨h.1.symm, fun h' => h.2 (h.1.trans h')⟩)
    have key2 := braid_flip_aux Q lam (s := s) (s' := ((s.swap a).swap b).swap a)
      (s'' := ((s.swap b).swap a).swap b) ha hb ha hb hb (StendhalTriple.swap_swap a _)
      ((congrArg (fun x : StendhalTriple lam ν => x.swap b) (StendhalTriple.swap_braid hab s)).trans
        (StendhalTriple.swap_swap b _)) (StendhalTriple.swap_braid hab s) 0
      (key.trans (add_zero _).symm)
    rw [add_zero] at key2
    exact congrArg op key2
  · rw [map_mul, map_mul, map_add, map_mul, map_mul, lift_flipGen_crossF, lift_flipGen_crossF,
      lift_flipGen_crossF, lift_flipGen_crossF, lift_flipGen_crossF, lift_flipGen_crossF,
      ← op_mul, ← op_mul, ← op_mul, ← op_mul, KLRAlgebra.map_divDiff, lift_flipGen_idemF,
      lift_flipGen_dotF, lift_flipGen_dotF, lift_flipGen_dotF,
      KLRAlgebra.divDiff_op _ (commute_idem_dot Q lam _ s) (commute_idem_dot Q lam _ s)
        (commute_idem_dot Q lam _ s) (commute_dot_dot Q lam _ _ s) (commute_dot_dot Q lam _ _ s)
        (commute_dot_dot Q lam _ _ s), ← op_add]
    have e0 : ((s.swap a).swap b).swap a = s := StendhalTriple.swap_swap_swap_eq_self hab hc1
    have key := braid_of_eq Q lam (s := ((s.swap a).swap b).swap a) ha hb hab
      (by rw [e0]; exact hc1) (by rw [e0]; exact hc2)
    have hdd : divDiff (Q ((((s.swap a).swap b).swap a).seq (lo a))
          ((((s.swap a).swap b).swap a).seq (hi a)))
        (idem Q lam (((s.swap a).swap b).swap a)) (dot Q lam (lo a) (((s.swap a).swap b).swap a))
        (dot Q lam (hi a) (((s.swap a).swap b).swap a))
        (dot Q lam (hi b) (((s.swap a).swap b).swap a)) =
      divDiff (Q (s.seq (lo a)) (s.seq (hi a))) (idem Q lam s) (dot Q lam (lo a) s)
        (dot Q lam (hi a) s) (dot Q lam (hi b) s) := by
      rw [e0]
    rw [hdd] at key
    exact congrArg op (braid_flip_aux Q lam (s := s) (s' := ((s.swap a).swap b).swap a)
      (s'' := ((s.swap b).swap a).swap b) ha hb ha hb hb (StendhalTriple.swap_swap a _)
      ((congrArg (fun x : StendhalTriple lam ν => x.swap b) (StendhalTriple.swap_braid hab s)).trans
        (StendhalTriple.swap_swap b _)) (StendhalTriple.swap_braid hab s) _ key)

/-- The lift of `flipGen` respects the relations that involve a red strand. -/
theorem flipGen_redRel ⦃p q : FreeAlgebra k (Gen lam ν)⦄ (h : RedRel lam p q) :
    FreeAlgebra.lift k (flipGen Q lam) p = FreeAlgebra.lift k (flipGen Q lam) q := by
  rcases h with ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ |
    ⟨a, m, s, t, u, h1, h2, h1', h2', hs, hu, hc, rfl, rfl⟩ |
    ⟨a, m, s, t, u, h1, h2, h1', h2', hs, hu, hc, rfl, rfl⟩ |
    ⟨a, m, r, s, t, h1, h2, h1', h2', hr, ht, hc, hne, rfl, rfl⟩ |
    ⟨a, m, r, s, t, h1, h2, h1', h2', hr, ht, hc, heq, rfl, rfl⟩
  · rw [map_mul, map_mul, map_pow, lift_flipGen_downF, lift_flipGen_upF, lift_flipGen_dotF,
      lift_flipGen_idemF, ← op_mul, ← op_pow, ← op_mul, down_mul_up,
      ((commute_idem_dot Q lam _ s).pow_right _).eq]
  · rw [map_mul, map_mul, map_pow, lift_flipGen_downF, lift_flipGen_upF, lift_flipGen_dotF,
      lift_flipGen_idemF, ← op_mul, ← op_pow, ← op_mul, up_mul_down,
      ((commute_idem_dot Q lam _ t).pow_right _).eq]
  · rw [map_mul, map_mul, map_mul, map_mul, lift_flipGen_upF, lift_flipGen_upF,
      lift_flipGen_upF, lift_flipGen_upF, lift_flipGen_crossF, lift_flipGen_crossF, ← op_mul,
      ← op_mul, ← op_mul, ← op_mul]
    have key := down_mul_down_mul_cross Q lam a h1' h2' hs hu hc
    rw [down_cast Q lam (StendhalTriple.swap_swap a s) (StendhalTriple.swap_swap a t),
      down_cast Q lam (StendhalTriple.swap_swap a t) (StendhalTriple.swap_swap a u)] at key
    rw [← mul_assoc, ← mul_assoc]
    exact congrArg op key.symm
  · rw [map_mul, map_mul, map_mul, map_mul, lift_flipGen_downF, lift_flipGen_downF,
      lift_flipGen_downF, lift_flipGen_downF, lift_flipGen_crossF, lift_flipGen_crossF, ← op_mul,
      ← op_mul, ← op_mul, ← op_mul]
    have key := up_mul_up_mul_cross Q lam a h1' h2' hs hu hc
    rw [up_cast Q lam (StendhalTriple.swap_swap a s) (StendhalTriple.swap_swap a t),
      up_cast Q lam (StendhalTriple.swap_swap a t) (StendhalTriple.swap_swap a u)] at key
    rw [← mul_assoc, ← mul_assoc]
    exact congrArg op key.symm
  · rw [map_mul, map_mul, map_mul, map_mul, lift_flipGen_upF, lift_flipGen_upF,
      lift_flipGen_downF, lift_flipGen_downF, lift_flipGen_crossF, lift_flipGen_crossF, ← op_mul,
      ← op_mul, ← op_mul, ← op_mul]
    have hne' : (s.swap a).seq (lo a) ≠ (s.swap a).seq (hi a) := by
      rw [StendhalTriple.swap_seq, Seq.swap_apply_lo, Seq.swap_apply_hi]
      exact hne.symm
    have key := up_mul_cross_mul_down_of_ne Q lam a h1' h2' hr ht hc hne'
    rw [up_cast Q lam (StendhalTriple.swap_swap a r) (StendhalTriple.swap_swap a s),
      down_cast Q lam (StendhalTriple.swap_swap a s) (StendhalTriple.swap_swap a t)] at key
    rw [← mul_assoc, ← mul_assoc]
    exact congrArg op key
  · rw [map_mul, map_mul, map_add, map_mul, map_mul, map_sum, lift_flipGen_upF, lift_flipGen_upF,
      lift_flipGen_downF, lift_flipGen_downF, lift_flipGen_crossF, lift_flipGen_crossF, ← op_mul,
      ← op_mul, ← op_mul, ← op_mul]
    have heq' : (s.swap a).seq (lo a) = (s.swap a).seq (hi a) := by
      rw [StendhalTriple.swap_seq, Seq.swap_apply_lo, Seq.swap_apply_hi]
      exact heq.symm
    have key := up_mul_cross_mul_down_of_eq Q lam a h1' h2' hr ht hc heq'
    rw [up_cast Q lam (StendhalTriple.swap_swap a r) (StendhalTriple.swap_swap a s),
      down_cast Q lam (StendhalTriple.swap_swap a s) (StendhalTriple.swap_swap a t)] at key
    have hsum : (∑ j ∈ Finset.range (lam m ((s.swap a).seq (lo a))),
        idem Q lam (s.swap a) * dot Q lam (lo a) (s.swap a) ^ j *
          dot Q lam (hi a) (s.swap a) ^ (lam m ((s.swap a).seq (lo a)) - 1 - j)) =
        ∑ j ∈ Finset.range (lam m (s.seq (lo a))),
          idem Q lam s * dot Q lam (lo a) s ^ j *
            dot Q lam (hi a) s ^ (lam m (s.seq (lo a)) - 1 - j) := by
      rw [StendhalTriple.swap_eq_self heq]
    rw [hsum] at key
    have hterm : ∀ j n : ℕ, FreeAlgebra.lift k (flipGen Q lam)
        (idemF s * dotF (lo a) s ^ j * dotF (hi a) s ^ n) =
        op (idem Q lam s * dot Q lam (lo a) s ^ j * dot Q lam (hi a) s ^ n) := by
      intro j n
      rw [map_mul, map_mul, map_pow, map_pow, lift_flipGen_idemF, lift_flipGen_dotF,
        lift_flipGen_dotF, ← op_pow, ← op_pow, ← op_mul, ← op_mul]
      have c1 := (commute_idem_dot Q lam (lo a) s).pow_right j
      have c2 := (commute_idem_dot Q lam (hi a) s).pow_right n
      have c3 := (commute_dot_dot Q lam (lo a) (hi a) s).pow_pow j n
      refine congrArg op ?_
      calc dot Q lam (hi a) s ^ n * (dot Q lam (lo a) s ^ j * idem Q lam s)
          = dot Q lam (hi a) s ^ n * (idem Q lam s * dot Q lam (lo a) s ^ j) := by rw [c1.eq]
        _ = idem Q lam s * dot Q lam (hi a) s ^ n * dot Q lam (lo a) s ^ j := by
          rw [← mul_assoc, c2.eq]
        _ = idem Q lam s * dot Q lam (lo a) s ^ j * dot Q lam (hi a) s ^ n := by
          rw [mul_assoc, mul_assoc, c3.eq]
    rw [Finset.sum_congr rfl fun j _ => hterm j _, ← Finset.op_sum, ← op_add, ← mul_assoc,
      ← mul_assoc]
    exact congrArg op key


/-- The reflected generators of `T̃^λ` satisfy its defining relations in the opposite
algebra. -/
theorem flipGen_rel ⦃p q : FreeAlgebra k (Gen lam ν)⦄ (h : Rel Q lam ν p q) :
    FreeAlgebra.lift k (flipGen Q lam) p = FreeAlgebra.lift k (flipGen Q lam) q := by
  rcases h with h | h | h | h
  exacts [flipGen_idemRel Q lam h, flipGen_isotopyRel Q lam h, flipGen_blackRel Q lam h,
    flipGen_redRel Q lam h]

/-- The reflection of diagrams about a horizontal axis, as a homomorphism from `T̃^λ` to its
opposite algebra. -/
noncomputable def flipHom : StendhalAlgebra Q lam ν →ₐ[k] (StendhalAlgebra Q lam ν)ᵐᵒᵖ :=
  lift Q lam (flipGen Q lam) (flipGen_rel Q lam)

/-- The antiinvolution of `T̃^λ` that reflects diagrams about a horizontal axis: the linear map
that reverses products, fixes idempotents and dots, sends the crossing of two black strands
from `s` to `s_a s` to the crossing from `s_a s` to `s`, and exchanges the two crossings of a
black strand with a red strand. -/
noncomputable def flip : StendhalAlgebra Q lam ν →ₗ[k] StendhalAlgebra Q lam ν :=
  (opLinearEquiv k).symm.toLinearMap ∘ₗ (flipHom Q lam).toLinearMap

/-- The reflection of `T̃^λ` is the homomorphism `flipHom` to the opposite algebra, read in
`T̃^λ`. -/
theorem flip_apply (x : StendhalAlgebra Q lam ν) : flip Q lam x = unop (flipHom Q lam x) := rfl

/-- The reflection reverses products. -/
theorem flip_mul (x y : StendhalAlgebra Q lam ν) :
    flip Q lam (x * y) = flip Q lam y * flip Q lam x := by
  rw [flip_apply, flip_apply, flip_apply, map_mul, unop_mul]

/-- The reflection fixes the unit. -/
theorem flip_one : flip Q lam (1 : StendhalAlgebra Q lam ν) = 1 := by
  rw [flip_apply, map_one, unop_one]

/-- The reflection fixes the idempotents `e(s)`. -/
theorem flip_idem (s : StendhalTriple lam ν) : flip Q lam (idem Q lam s) = idem Q lam s := by
  rw [flip_apply, flipHom, lift_idem]
  rfl

/-- The reflection fixes the dots. -/
theorem flip_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    flip Q lam (dot Q lam a s) = dot Q lam a s := by
  rw [flip_apply, flipHom, lift_dot]
  rfl

/-- The reflection of the crossing of two black strands from `s` to `s_a s` is the crossing
from `s_a s` to `s`. -/
theorem flip_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν) (h : s.Adjacent a) :
    flip Q lam (cross Q lam a s h) = cross Q lam a (s.swap a) h := by
  rw [flip_apply, flipHom, lift_cross]
  rfl

/-- The reflection of the crossing `up` of a black strand with a red strand is the crossing
`down`. -/
theorem flip_up {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    flip Q lam (up Q lam h) = down Q lam h := by
  rw [flip_apply, flipHom, lift_up]
  rfl

/-- The reflection of the crossing `down` of a black strand with a red strand is the crossing
`up`. -/
theorem flip_down {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    flip Q lam (down Q lam h) = up Q lam h := by
  rw [flip_apply, flipHom, lift_down]
  rfl

/-- The reflection fixes the scalars. -/
theorem flip_algebraMap (r : k) :
    flip Q lam (algebraMap k (StendhalAlgebra Q lam ν) r) = algebraMap k _ r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, flip_one]

/-- The reflection is an involution. -/
theorem flip_flip (x : StendhalAlgebra Q lam ν) : flip Q lam (flip Q lam x) = x := by
  obtain ⟨p, rfl⟩ := mk_surjective Q lam x
  induction p using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, flip_algebraMap, flip_algebraMap]
  | grade1 g =>
    rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · exact (congrArg (flip Q lam) (flip_idem Q lam s)).trans (flip_idem Q lam s)
    · exact (congrArg (flip Q lam) (flip_dot Q lam a s)).trans (flip_dot Q lam a s)
    · refine (congrArg (flip Q lam) (flip_cross Q lam a s h)).trans ?_
      rw [flip_cross, cross_cast Q lam (StendhalTriple.swap_swap a s)]
      rfl
    · exact (congrArg (flip Q lam) (flip_up Q lam h)).trans (flip_down Q lam h)
    · exact (congrArg (flip Q lam) (flip_down Q lam h)).trans (flip_up Q lam h)
  | mul p q hp hq => rw [map_mul, flip_mul, flip_mul, hp, hq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

/-- The reflection preserves degrees, for a symmetric form `c`. -/
theorem flip_mem_grading (c : I → I → ℤ) (d : I → ℤ) (hc : ∀ i j, c i j = c j i) {n : ℤ}
    {x : StendhalAlgebra Q lam ν} (hx : x ∈ grading c d Q lam ν n) :
    flip Q lam x ∈ grading c d Q lam ν n := by
  refine map_mem_of_mem_grading Q lam c d (flipHom Q lam)
    (fun n => (grading c d Q lam ν n).comap (opLinearEquiv k).symm.toLinearMap)
    (one_mem_grading Q lam c d) (fun m n x y hx hy => ?_) (fun g => ?_) hx
  · show unop (x * y) ∈ grading c d Q lam ν (m + n)
    rw [unop_mul, add_comm]
    exact mul_mem_grading Q lam c d hy hx
  · rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · show flip Q lam (idem Q lam s) ∈ grading c d Q lam ν 0
      rw [flip_idem]
      exact idem_mem_grading Q lam c d s
    · show flip Q lam (dot Q lam a s) ∈ grading c d Q lam ν (2 * d (s.seq a))
      rw [flip_dot]
      exact dot_mem_grading Q lam c d a s
    · show flip Q lam (cross Q lam a s h) ∈
        grading c d Q lam ν (-c (s.seq (lo a)) (s.seq (hi a)))
      have h1 := cross_mem_grading Q lam c d a (s.swap a) h
      rw [StendhalTriple.swap_seq, Seq.swap_apply_lo, Seq.swap_apply_hi, hc] at h1
      rw [flip_cross]
      exact h1
    · show flip Q lam (up Q lam h) ∈
        grading c d Q lam ν (d (s.seq h.strand) * lam m (s.seq h.strand))
      rw [flip_up]
      exact down_mem_grading Q lam c d h
    · show flip Q lam (down Q lam h) ∈
        grading c d Q lam ν (d (s.seq h.strand) * lam m (s.seq h.strand))
      rw [flip_down]
      exact up_mem_grading Q lam c d h

end StendhalAlgebra

namespace TensorProductAlgebra

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The reflection of diagrams about a horizontal axis, as a homomorphism from `T^λ` to its
opposite algebra: the reflection of a violated diagram is violated. -/
noncomputable def flipHom :
    TensorProductAlgebra Q lam ν →ₐ[k] (TensorProductAlgebra Q lam ν)ᵐᵒᵖ :=
  lift Q lam ((AlgHom.op (mk Q lam)).comp (StendhalAlgebra.flipHom Q lam)) fun s hs => by
    have h1 : StendhalAlgebra.flipHom Q lam (StendhalAlgebra.idem Q lam s) =
        op (StendhalAlgebra.idem Q lam s) := by
      rw [StendhalAlgebra.flipHom, StendhalAlgebra.lift_idem]
      rfl
    rw [AlgHom.comp_apply, h1, AlgHom.op_apply_apply, unop_op, mk_idem,
      idem_eq_zero_of_isViolated Q lam hs, op_zero]

/-- The antiinvolution of `T^λ` that reflects diagrams about a horizontal axis: the linear map
that reverses products and is induced by the reflection of `T̃^λ`. It fixes the idempotents
`e(s)`. -/
noncomputable def flip : TensorProductAlgebra Q lam ν →ₗ[k] TensorProductAlgebra Q lam ν :=
  (opLinearEquiv k).symm.toLinearMap ∘ₗ (flipHom Q lam).toLinearMap

/-- The reflection of `T^λ` is the homomorphism `flipHom` to the opposite algebra, read in
`T^λ`. -/
theorem flip_apply (x : TensorProductAlgebra Q lam ν) :
    flip Q lam x = unop (flipHom Q lam x) := rfl

/-- The reflection of `T^λ` is induced by the reflection of `T̃^λ`. -/
theorem flip_mk (x : StendhalAlgebra Q lam ν) :
    flip Q lam (mk Q lam x) = mk Q lam (StendhalAlgebra.flip Q lam x) := by
  rw [flip_apply, flipHom, lift_mk, AlgHom.comp_apply, AlgHom.op_apply_apply, unop_op]
  rfl

/-- The reflection reverses products. -/
theorem flip_mul (x y : TensorProductAlgebra Q lam ν) :
    flip Q lam (x * y) = flip Q lam y * flip Q lam x := by
  rw [flip_apply, flip_apply, flip_apply, map_mul, unop_mul]

/-- The reflection fixes the idempotents `e(s)`. -/
theorem flip_idem (s : StendhalTriple lam ν) : flip Q lam (idem Q lam s) = idem Q lam s := by
  rw [idem, flip_mk, StendhalAlgebra.flip_idem]

/-- The reflection is an involution. -/
theorem flip_flip (x : TensorProductAlgebra Q lam ν) : flip Q lam (flip Q lam x) = x := by
  obtain ⟨y, rfl⟩ := mk_surjective Q lam x
  rw [flip_mk, flip_mk, StendhalAlgebra.flip_flip]

/-- The reflection preserves degrees, for a symmetric form `c`. -/
theorem flip_mem_grading (c : I → I → ℤ) (d : I → ℤ) (hc : ∀ i j, c i j = c j i) {n : ℤ}
    {x : TensorProductAlgebra Q lam ν} (hx : x ∈ grading c d Q lam ν n) :
    flip Q lam x ∈ grading c d Q lam ν n := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact (flip_mk Q lam y).symm ▸
    mk_mem_grading Q lam c d (StendhalAlgebra.flip_mem_grading Q lam c d hc hy)

end TensorProductAlgebra

end KLR
