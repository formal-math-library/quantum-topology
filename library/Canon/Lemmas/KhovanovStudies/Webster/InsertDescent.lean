import Canon.FoamCategories.Webster.Coevaluation
import Canon.Lemmas.KLR.TensorProductAlgebra
import Canon.Lemmas.KLR.StrandEmbedding

/-!
# Diagrams placed below the maximum of a cap and the local relations

A diagram of `T̃^{(μ, μ*)}` drawn below the maximum of a cap, with the strands outside straight,
is sent generator by generator to generators of `T̃^{λ⁺}`. The local relations go to local
relations, except the one that the idempotents add up to `1`, whose image is the idempotent of
the frame. Hence `FoamCat.Webster.insertDiagram`, cut by that idempotent, is a non-unital
homomorphism out of `T̃^{(μ, μ*)}`.

## Main statements

* `FloerLinks.Webster.InsertDescent.exists_hom_insertDiagram`: the descent.
* `FloerLinks.Webster.InsertDescent.capTensor_insertDiagram_congr`: below a cap the placed
  diagram depends only on its class in `T̃^{(μ, μ*)}`.
-/

universe u v

namespace FloerLinks.Webster.InsertDescent

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLRAlgebra (Seq lo hi)
open KLR.StendhalAlgebra (Gen idemF dotF crossF upF downF)

variable {I : Type u} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}
  {ν g : Multiset I}

section Places

variable (x : CapPlace lamPlus j ν)

/-- The maximum has at most all the strands on its left. -/
theorem pos_le : x.pos ≤ Multiset.card ν :=
  Nat.le_of_lt_succ x.1.2.isLt

/-- The place below the cap of a black strand that leaves its maximum. -/
def place (a : Fin (Multiset.card g)) : Fin (Multiset.card (ν + g)) :=
  ⟨x.pos + a, by have := pos_le x; rw [Multiset.card_add]; omega⟩

/-- The pair of places below the cap of two neighbouring strands that leave its maximum. -/
def pair (a : Fin (Multiset.card g - 1)) : Fin (Multiset.card (ν + g) - 1) :=
  ⟨x.pos + a, by have := pos_le x; rw [Multiset.card_add]; omega⟩

/-- The red strand below the cap that is the `m`-th end of the cap. -/
def redEnd (j : Fin (l + 1)) (m : Fin 2) : Fin (l + 2) :=
  ⟨j + m, by omega⟩

/-- The two ends of a cap are different red strands. -/
theorem redEnd_injective : Function.Injective (redEnd j) := fun _ _ h =>
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- Different strands from the maximum get different places below the cap. -/
theorem place_injective : Function.Injective (place (g := g) x) := fun _ _ h =>
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- Different pairs from the maximum get different pairs below the cap. -/
theorem pair_injective : Function.Injective (pair (g := g) x) := fun _ _ h =>
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- The left strand of a pair below the cap. -/
theorem lo_pair (a : Fin (Multiset.card g - 1)) : lo (pair x a) = place x (lo a) := rfl

/-- The right strand of a pair below the cap. -/
theorem hi_pair (a : Fin (Multiset.card g - 1)) : hi (pair x a) = place x (hi a) :=
  Fin.ext (show x.pos + (a : ℕ) + 1 = x.pos + ((a : ℕ) + 1) from Nat.add_assoc _ _ _)

variable (s : StendhalTriple (capPair lamPlus j) g)

/-- The list below the cap, entry by entry. -/
theorem getElem?_insertList (i : ℕ) :
    (insertList x s.seq)[i]? =
      if i < x.pos then (List.ofFn x.triple.seq.1)[i]?
      else if i < x.pos + Multiset.card g then (List.ofFn s.seq.1)[i - x.pos]?
      else (List.ofFn x.triple.seq.1)[i - Multiset.card g]? := by
  have hp := pos_le x
  have hlen : ((List.ofFn x.triple.seq.1).take x.pos).length = x.pos := by
    rw [List.length_take, List.length_ofFn, min_eq_left hp]
  unfold insertList
  split_ifs with h1 h2
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt h1]
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), hlen]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    congr 1
    simp
    omega

/-- The label at a place below the cap is the entry of the list. -/
theorem getElem?_seq (c : Fin (Multiset.card (ν + g))) :
    some ((insertTriple x s).seq c) = (insertList x s.seq)[(c : ℕ)]? := by
  refine (List.getElem?_eq_getElem _).symm.trans ?_
  rfl

/-- The strands that leave the maximum keep their labels. -/
theorem seq_place (a : Fin (Multiset.card g)) :
    (insertTriple x s).seq (place x a) = s.seq a := by
  have h := getElem?_seq x s (place x a)
  rw [getElem?_insertList, show ((place x a : Fin _) : ℕ) = x.pos + a from rfl, if_neg (by omega),
    if_pos (by have := a.isLt; omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem (by simp), List.getElem_ofFn] at h
  exact Option.some_injective _ h

/-- The red ends of the cap below it. -/
theorem kappa_redEnd (m : Fin 2) :
    ((insertTriple x s).kappa (redEnd j m) : ℕ) = x.pos + s.kappa m := by
  show insertKappa x s _ = _
  have := m.isLt
  unfold insertKappa redEnd
  rw [dif_neg (by simp), dif_pos (by simp; omega)]
  simp

/-- The other red strands are on the left or on the right of all strands from the maximum. -/
theorem kappa_of_ne (r : Fin (l + 2)) (hr : ∀ m, redEnd j m ≠ r) :
    ((insertTriple x s).kappa r : ℕ) ≤ x.pos ∨
      x.pos + Multiset.card g ≤ (insertTriple x s).kappa r := by
  show insertKappa x s r ≤ x.pos ∨ _ ≤ insertKappa x s r
  unfold insertKappa
  split_ifs with h1 h2
  · exact .inl ((x.2 ⟨r, by omega⟩).1 h1)
  · exact absurd (Fin.ext (show (j : ℕ) + (r - j) = r by omega)) (hr ⟨r - j, by omega⟩)
  · refine .inr ?_
    have h : x.pos ≤ (x.triple.kappa ⟨r - 2, by omega⟩ : ℕ) :=
      (x.2 ⟨r - 2, by omega⟩).2 (by simp; omega)
    omega

variable {s}

/-- Neighbours from the maximum stay neighbours below the cap. -/
theorem adjacent {a : Fin (Multiset.card g - 1)} (h : s.Adjacent a) :
    (insertTriple x s).Adjacent (pair x a) := by
  intro r
  show _ ≠ x.pos + (a : ℕ) + 1
  by_cases hr : ∃ m, redEnd j m = r
  · obtain ⟨m, rfl⟩ := hr
    rw [kappa_redEnd]
    have := h m
    change (s.kappa m : ℕ) ≠ (a : ℕ) + 1 at this
    omega
  · push Not at hr
    have := a.isLt
    rcases kappa_of_ne x s r hr with h' | h' <;> omega

variable (s)

/-- Exchanging two strands from the maximum exchanges them below the cap. -/
theorem insertTriple_swap (a : Fin (Multiset.card g - 1)) :
    insertTriple x (s.swap a) = (insertTriple x s).swap (pair x a) := by
  refine StendhalTriple.ext (Subtype.ext (funext fun c => Option.some_injective _ ?_)) rfl
  have ha := a.isLt
  show some ((insertTriple x (s.swap a)).seq c) =
    some ((insertTriple x s).seq (Equiv.swap (lo (pair x a)) (hi (pair x a)) c))
  rw [getElem?_seq, getElem?_seq, getElem?_insertList, getElem?_insertList]
  by_cases hc : x.pos ≤ (c : ℕ) ∧ (c : ℕ) < x.pos + Multiset.card g
  · obtain ⟨e, he⟩ : ∃ e : Fin (Multiset.card g), c = place x e :=
      ⟨⟨c - x.pos, by omega⟩, Fin.ext (by show (c : ℕ) = x.pos + (c - x.pos); omega)⟩
    have hswap : Equiv.swap (lo (pair x a)) (hi (pair x a)) c =
        place x (Equiv.swap (lo a) (hi a) e) := by
      rw [he, lo_pair, hi_pair, (place_injective x).map_swap]
    rw [hswap, he]
    simp only [show ∀ e : Fin (Multiset.card g), ((place x e : Fin _) : ℕ) = x.pos + e from
      fun _ => rfl, Nat.not_lt.2 (Nat.le_add_right _ _), if_false, Nat.add_sub_cancel_left]
    rw [if_pos (by omega), if_pos (by omega), List.getElem?_eq_getElem (by simp),
      List.getElem?_eq_getElem (by simp), List.getElem_ofFn, List.getElem_ofFn]
    rfl
  · have hlo : c ≠ lo (pair x a) := fun e => hc (by
      rw [e]; exact ⟨Nat.le_add_right _ _, by show x.pos + (a : ℕ) < _; omega⟩)
    have hhi : c ≠ hi (pair x a) := fun e => hc (by
      rw [e]; exact ⟨by show _ ≤ x.pos + (a : ℕ) + 1; omega,
        by show x.pos + (a : ℕ) + 1 < _; omega⟩)
    rw [Equiv.swap_apply_of_ne_of_ne hlo hhi]
    split_ifs <;> first | rfl | omega

/-- Different arrangements at the maximum are different below the cap. -/
theorem insertTriple_injective :
    Function.Injective (insertTriple (g := g) x) := fun s t h => by
  refine StendhalTriple.ext (Subtype.ext (funext fun a => ?_))
    (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
  · show s.seq a = t.seq a
    rw [← seq_place x s, ← seq_place x t, h]
  · have := congrArg (fun u : StendhalTriple lamPlus (ν + g) => (u.kappa (redEnd j m) : ℕ)) h
    simp only [kappa_redEnd] at this
    omega

variable {s} {t : StendhalTriple (capPair lamPlus j) g}

/-- A step at the maximum is a step below the cap. -/
theorem step {m : Fin 2} (h : s.Step m t) :
    (insertTriple x s).Step (redEnd j m) (insertTriple x t) := by
  refine ⟨Subtype.ext (funext fun c => Option.some_injective _ ?_), ?_, fun r hr => Fin.ext ?_⟩
  · show some ((insertTriple x t).seq c) = some ((insertTriple x s).seq c)
    rw [getElem?_seq, getElem?_seq, h.1]
  · rw [kappa_redEnd, kappa_redEnd, h.2.1]
    omega
  · show insertKappa x t r = insertKappa x s r
    unfold insertKappa
    split_ifs with h1 h2
    · rfl
    · rw [h.2.2 ⟨r - j, by omega⟩ fun e => hr (Fin.ext (by
        rw [← e]; show (r : ℕ) = j + (r - j); omega))]
    · rfl

/-- The strand of a step below the cap is that of the step at the maximum. -/
theorem strand {m : Fin 2} (h : s.Step m t) : (step x h).strand = place x h.strand :=
  Fin.ext (kappa_redEnd x s m)

/-- The labels of the two ends of the cap. -/
theorem capPair_apply (m : Fin 2) : capPair lamPlus j m = lamPlus (redEnd j m) := by
  fin_cases m <;> rfl

/-- A step between exchanged arrangements stays one below the cap. -/
theorem step_swap {m : Fin 2} {a : Fin (Multiset.card g - 1)}
    (h : (s.swap a).Step m (t.swap a)) :
    ((insertTriple x s).swap (pair x a)).Step (redEnd j m)
      ((insertTriple x t).swap (pair x a)) := by
  rw [← insertTriple_swap, ← insertTriple_swap]
  exact step x h

end Places

section Free

variable {k : Type v} [CommRing k] (x : CapPlace lamPlus j ν)

/-- The generator with the same picture below the maximum, the other strands straight. -/
def frameGen : Gen (capPair lamPlus j) g → Gen lamPlus (ν + g)
  | Sum.inl s => Sum.inl (insertTriple x s)
  | Sum.inr (Sum.inl (a, s)) => Sum.inr (Sum.inl (place x a, insertTriple x s))
  | Sum.inr (Sum.inr (Sum.inl ⟨(a, s), h⟩)) =>
    Sum.inr (Sum.inr (Sum.inl ⟨(pair x a, insertTriple x s), adjacent x h⟩))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(m, s, t), h⟩))) =>
    Sum.inr (Sum.inr (Sum.inr (Sum.inl
      ⟨(redEnd j m, insertTriple x s, insertTriple x t), step x h⟩)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(m, s, t), h⟩))) =>
    Sum.inr (Sum.inr (Sum.inr (Sum.inr
      ⟨(redEnd j m, insertTriple x s, insertTriple x t), step x h⟩)))

/-- The map of free algebras given by the pictures. -/
noncomputable def frameMap :
    FreeAlgebra k (Gen (capPair lamPlus j) g) →ₐ[k] FreeAlgebra k (Gen lamPlus (ν + g)) :=
  FreeAlgebra.lift k fun y => FreeAlgebra.ι k (frameGen x y)

/-- The picture of a straight diagram. -/
@[simp]
theorem frameMap_idemF (s : StendhalTriple (capPair lamPlus j) g) :
    frameMap x (idemF s : FreeAlgebra k (Gen (capPair lamPlus j) g)) = idemF (insertTriple x s) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The picture of a dot. -/
@[simp]
theorem frameMap_dotF (a : Fin (Multiset.card g)) (s : StendhalTriple (capPair lamPlus j) g) :
    frameMap x (dotF a s : FreeAlgebra k (Gen (capPair lamPlus j) g)) =
      dotF (place x a) (insertTriple x s) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The picture of a crossing of black strands. -/
@[simp]
theorem frameMap_crossF (a : Fin (Multiset.card g - 1)) (s : StendhalTriple (capPair lamPlus j) g)
    (h : s.Adjacent a) :
    frameMap x (crossF a s h : FreeAlgebra k (Gen (capPair lamPlus j) g)) =
      crossF (pair x a) (insertTriple x s) (adjacent x h) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The picture of a red crossing towards the left. -/
@[simp]
theorem frameMap_upF {m : Fin 2} {s t : StendhalTriple (capPair lamPlus j) g}
    (h : s.Step m t) :
    frameMap x (upF h : FreeAlgebra k (Gen (capPair lamPlus j) g)) = upF (step x h) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The picture of a red crossing towards the right. -/
@[simp]
theorem frameMap_downF {m : Fin 2} {s t : StendhalTriple (capPair lamPlus j) g}
    (h : s.Step m t) :
    frameMap x (downF h : FreeAlgebra k (Gen (capPair lamPlus j) g)) = downF (step x h) :=
  FreeAlgebra.lift_ι_apply _ _

variable {p q : FreeAlgebra k (Gen (capPair lamPlus j) g)}

/-- Relations of composition go to such relations, except the partition of the unit. -/
theorem frameMap_idemRel (h : StendhalAlgebra.IdemRel p q) :
    StendhalAlgebra.IdemRel (frameMap x p) (frameMap x q) ∨
      (p = ∑ᶠ s : StendhalTriple (capPair lamPlus j) g, idemF s ∧ q = 1) := by
  rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | h | ⟨a, s, rfl, rfl⟩ |
    ⟨a, s, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩
  · exact Or.inl (Or.inl ⟨insertTriple x s, by simp, by simp⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨insertTriple x s, insertTriple x t, (insertTriple_injective x).ne hst, by simp, by simp⟩))
  · exact Or.inr h
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨place x a, insertTriple x s, by simp, by simp⟩))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pair x a, insertTriple x s, adjacent x h,
      by simp [insertTriple_swap], by simp⟩)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨redEnd j m, insertTriple x s, insertTriple x t, step x h,
      by simp, by simp⟩))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨redEnd j m, insertTriple x s, insertTriple x t, step x h,
      by simp, by simp⟩))))))

/-- Isotopy relations go to isotopy relations. -/
theorem frameMap_isotopyRel (h : StendhalAlgebra.IsotopyRel p q) :
    StendhalAlgebra.IsotopyRel (frameMap x p) (frameMap x q) := by
  rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, b, s, h, hb1, hb2, rfl, rfl⟩ |
    ⟨a, b, s, ha, hb, hab, h1, h2, rfl, rfl⟩ | ⟨b, m, s, t, h, rfl, rfl⟩ |
    ⟨b, m, s, t, h, rfl, rfl⟩ | ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ |
    ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ | ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩
  · exact Or.inl ⟨place x a, place x b, insertTriple x s, by simp, by simp⟩
  · exact Or.inr (Or.inl ⟨pair x a, place x b, insertTriple x s, adjacent x h,
      by rw [lo_pair]; exact (place_injective x).ne hb1,
      by rw [hi_pair]; exact (place_injective x).ne hb2,
      by simp, by simp [insertTriple_swap]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨pair x a, pair x b, insertTriple x s, adjacent x ha, adjacent x hb,
      (pair_injective x).ne hab,
      by rw [hi_pair, lo_pair]; exact (place_injective x).ne h1,
      by rw [hi_pair, lo_pair]; exact (place_injective x).ne h2,
      by simp [insertTriple_swap], by simp [insertTriple_swap]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨place x b, redEnd j m, insertTriple x s, insertTriple x t, step x h, by simp,
      by simp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨place x b, redEnd j m, insertTriple x s, insertTriple x t, step x h,
      by simp, by simp⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pair x a, redEnd j m, insertTriple x s, insertTriple x t,
      step x h, step_swap x h', adjacent x hs, adjacent x ht, by simp,
      by simp [insertTriple_swap]⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pair x a, redEnd j m, insertTriple x s, insertTriple x t,
      step x h, step_swap x h', adjacent x hs, adjacent x ht, by simp,
      by simp [insertTriple_swap]⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨redEnd j m,
      redEnd j m', insertTriple x s, insertTriple x t, insertTriple x t', insertTriple x u, step x h1, step x h2, step x h1', step x h2',
      redEnd_injective.ne hm, by simp, by simp⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨redEnd j m,
      redEnd j m', insertTriple x s, insertTriple x t, insertTriple x t', insertTriple x u, step x h1, step x h2, step x h1', step x h2',
      redEnd_injective.ne hm, by simp, by simp⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨redEnd j m,
      redEnd j m', insertTriple x s, insertTriple x t, insertTriple x t', insertTriple x u, step x h1, step x h2, step x h1', step x h2',
      redEnd_injective.ne hm, by simp, by simp⟩))))))))

/-- Relations between black strands go to such relations. -/
theorem frameMap_blackRel (Q : I → I → MvPolynomial (Fin 2) k)
    (h : StendhalAlgebra.BlackRel Q p q) :
    StendhalAlgebra.BlackRel Q (frameMap x p) (frameMap x q) := by
  rcases h with ⟨a, s, h, hne, rfl, rfl⟩ | ⟨a, s, h, hne, rfl, rfl⟩ | ⟨a, s, h, heq, rfl, rfl⟩ |
    ⟨a, s, h, heq, rfl, rfl⟩ | ⟨a, s, h, heq, rfl, rfl⟩ | ⟨a, s, h, hne, rfl, rfl⟩ |
    ⟨a, b, s, ha, hb, hab, hn, rfl, rfl⟩ | ⟨a, b, s, ha, hb, hab, h1, h2, rfl, rfl⟩
  · exact Or.inl ⟨pair x a, insertTriple x s, adjacent x h, by simpa [lo_pair, hi_pair, seq_place] using hne,
      by simp [lo_pair], by simp [insertTriple_swap, hi_pair]⟩
  · exact Or.inr (Or.inl ⟨pair x a, insertTriple x s, adjacent x h,
      by simpa [lo_pair, hi_pair, seq_place] using hne,
      by simp [hi_pair], by simp [insertTriple_swap, lo_pair]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨pair x a, insertTriple x s, adjacent x h,
      by simpa [lo_pair, hi_pair, seq_place] using heq,
      by simp [lo_pair], by simp [hi_pair]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨pair x a, insertTriple x s, adjacent x h,
      by simpa [lo_pair, hi_pair, seq_place] using heq, by simp [hi_pair], by simp [lo_pair]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pair x a, insertTriple x s, adjacent x h,
      by simpa [lo_pair, hi_pair, seq_place] using heq,
      by simp [insertTriple_swap], by simp⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pair x a, insertTriple x s, adjacent x h,
      by simpa [lo_pair, hi_pair, seq_place] using hne, by simp [insertTriple_swap],
      by simp [KLRAlgebra.map_evalTwo, lo_pair, hi_pair, seq_place]⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pair x a, pair x b, insertTriple x s,
      adjacent x ha, adjacent x hb, by rw [hi_pair, lo_pair, hab],
      by simpa [lo_pair, hi_pair, seq_place] using hn,
      by simp [insertTriple_swap], by simp [insertTriple_swap]⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pair x a, pair x b, insertTriple x s,
      adjacent x ha, adjacent x hb, by rw [hi_pair, lo_pair, hab],
      by simpa [lo_pair, hi_pair, seq_place] using h1,
      by simpa [lo_pair, hi_pair, seq_place] using h2, by simp [insertTriple_swap],
      by simp [KLRAlgebra.map_divDiff, insertTriple_swap, lo_pair, hi_pair, seq_place]⟩))))))

/-- Relations with a red strand go to such relations. -/
theorem frameMap_redRel (h : StendhalAlgebra.RedRel (capPair lamPlus j) p q) :
    StendhalAlgebra.RedRel lamPlus (frameMap x p) (frameMap x q) := by
  have hlo : ∀ {s t : StendhalTriple (capPair lamPlus j) g} {m : Fin 2}
      {a : Fin (Multiset.card g - 1)} (h : s.Step m t), h.strand = lo a →
        (step x h).strand = lo (pair x a) := fun h ha => by rw [strand x h, ha, lo_pair]
  rcases h with ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ |
    ⟨a, m, s, t, u, h1, h2, h1', h2', hs, hu, hstr, rfl, rfl⟩ |
    ⟨a, m, s, t, u, h1, h2, h1', h2', hs, hu, hstr, rfl, rfl⟩ |
    ⟨a, m, r, s, t, h1, h2, h1', h2', hr, ht, hstr, hne, rfl, rfl⟩ |
    ⟨a, m, r, s, t, h1, h2, h1', h2', hr, ht, hstr, heq, rfl, rfl⟩
  · exact Or.inl ⟨redEnd j m, insertTriple x s, insertTriple x t, step x h, by simp,
      by rw [strand x h, seq_place, ← capPair_apply (lamPlus := lamPlus)]; simp⟩
  · exact Or.inr (Or.inl ⟨redEnd j m, insertTriple x s, insertTriple x t, step x h, by simp,
      by rw [strand x h, seq_place, ← capPair_apply (lamPlus := lamPlus)]; simp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨pair x a, redEnd j m, insertTriple x s, insertTriple x t, insertTriple x u, step x h1, step x h2,
      step_swap x h1', step_swap x h2', adjacent x hs, adjacent x hu, hlo h1 hstr,
      by simp [insertTriple_swap], by simp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨pair x a, redEnd j m, insertTriple x s, insertTriple x t, insertTriple x u, step x h1, step x h2,
      step_swap x h1', step_swap x h2', adjacent x hs, adjacent x hu, hlo h1 hstr,
      by simp [insertTriple_swap], by simp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pair x a, redEnd j m, insertTriple x r, insertTriple x s, insertTriple x t, step x h1,
      step x h2, step_swap x h1', step_swap x h2', adjacent x hr, adjacent x ht, hlo h1 hstr,
      by simpa [lo_pair, hi_pair, seq_place] using hne, by simp [insertTriple_swap],
      by simp [insertTriple_swap]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pair x a, redEnd j m, insertTriple x r, insertTriple x s, insertTriple x t, step x h1,
      step x h2, step_swap x h1', step_swap x h2', adjacent x hr, adjacent x ht, hlo h1 hstr,
      by simpa [lo_pair, hi_pair, seq_place] using heq, by simp [insertTriple_swap],
      by rw [lo_pair, hi_pair, seq_place, ← capPair_apply (lamPlus := lamPlus)]; simp [insertTriple_swap]⟩))))

/-- The local relations go to local relations, except the partition of the unit. -/
theorem frameMap_rel (Q : I → I → MvPolynomial (Fin 2) k)
    (h : StendhalAlgebra.Rel Q (capPair lamPlus j) g p q) :
    StendhalAlgebra.Rel Q lamPlus (ν + g) (frameMap x p) (frameMap x q) ∨
      (p = ∑ᶠ s : StendhalTriple (capPair lamPlus j) g, idemF s ∧ q = 1) := by
  rcases h with h | h | h | h
  · exact (frameMap_idemRel x h).imp Or.inl id
  · exact Or.inl (Or.inr (Or.inl (frameMap_isotopyRel x h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (frameMap_blackRel x Q h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (frameMap_redRel x h))))

end Free

section Algebra

variable {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) {n : ℕ}
  {lam : Fin n → I → ℕ} {μ : Multiset I} {s t : StendhalTriple lam μ}

/-- The dots at one arrangement. -/
theorem dotAt_mul (b : Fin (Multiset.card μ)) :
    dotAt Q lam (b : ℕ) * TensorProductAlgebra.idem Q lam s =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam b s) := by
  classical
  rw [dotAt, dif_pos b.isLt, finsum_eq_sum_of_fintype]
  refine (Finset.sum_mul _ _ _).trans ((Finset.sum_eq_single s (fun u _ hu => ?_)
    (fun h => absurd (Finset.mem_univ s) h)).trans ?_)
  · rw [← StendhalAlgebra.dot_mul_idem Q _ _ u, TensorProductAlgebra.idem, ← map_mul, mul_assoc,
      StendhalAlgebra.idem_mul_idem_of_ne Q _ hu, mul_zero, map_zero]
  · rw [TensorProductAlgebra.idem, ← map_mul]
    exact congrArg _ (StendhalAlgebra.dot_mul_idem Q _ _ _)

/-- The crossings at one arrangement. -/
theorem crossAt_mul {b : Fin (Multiset.card μ - 1)} (h : s.Adjacent b) :
    crossAt Q lam (b : ℕ) * TensorProductAlgebra.idem Q lam s =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam b s h) := by
  classical
  rw [crossAt, dif_pos b.isLt, finsum_eq_sum_of_fintype]
  refine (Finset.sum_mul _ _ _).trans ((Finset.sum_eq_single ⟨s, h⟩ (fun u _ hu => ?_)
    (fun h' => absurd (Finset.mem_univ _) h')).trans ?_)
  · rw [← StendhalAlgebra.cross_mul_idem Q lam _ u.1 u.2, TensorProductAlgebra.idem, ← map_mul,
      mul_assoc, StendhalAlgebra.idem_mul_idem_of_ne Q _ fun e => hu (Subtype.ext e), mul_zero,
      map_zero]
  · rw [TensorProductAlgebra.idem, ← map_mul]
    exact congrArg _ (StendhalAlgebra.cross_mul_idem Q lam _ s h)

/-- A step is not a step back. -/
theorem not_step_back {m : Fin n} (h : s.Step m t) : ¬ t.Step m s := fun h' => by
  have h1 : (t.kappa m : ℕ) = Nat.succ (s.kappa m) := h.2.1
  have h2 : (s.kappa m : ℕ) = Nat.succ (t.kappa m) := h'.2.1
  omega

/-- A step changes the arrangement. -/
theorem step_ne {m : Fin n} (h : s.Step m t) : s ≠ t := by
  rintro rfl
  exact not_step_back h h

/-- Between the two arrangements of a step only its own crossing is left. -/
theorem idem_redAt_idem {m : Fin n} (h : s.Step m t) :
    TensorProductAlgebra.idem Q lam t * redAt Q lam m * TensorProductAlgebra.idem Q lam s =
        TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h) ∧
      TensorProductAlgebra.idem Q lam s * redAt Q lam m * TensorProductAlgebra.idem Q lam t =
        TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h) := by
  classical
  let E := StendhalAlgebra.idem Q lam (ν := μ)
  have hzero : ∀ {a b a' b' : StendhalTriple lam μ} (X : StendhalAlgebra Q lam μ),
      a ≠ a' ∨ b' ≠ b → E a * (E a' * X * E b') * E b = 0 := by
    rintro a b a' b' X (z | z)
    · simp only [← mul_assoc, E, StendhalAlgebra.idem_mul_idem_of_ne Q _ z, zero_mul]
    · simp only [mul_assoc, E, StendhalAlgebra.idem_mul_idem_of_ne Q _ z, mul_zero]
  refine ⟨?_, ?_⟩ <;>
  · rw [redAt, finsum_eq_sum_of_fintype]
    refine ((congrArg (· * _) (Finset.mul_sum _ _ _)).trans (Finset.sum_mul _ _ _)).trans
      ((Finset.sum_eq_single ⟨(s, t), h⟩ (fun y _ hy => ?_)
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_)
    · obtain ⟨⟨a, b⟩, hab⟩ := y
      simp only [TensorProductAlgebra.idem, mul_add, add_mul, ← map_mul]
      rw [← StendhalAlgebra.idem_mul_up_mul_idem Q _ hab,
        ← StendhalAlgebra.idem_mul_down_mul_idem Q _ hab]
      rw [hzero _ ?_, hzero _ ?_, map_zero, add_zero]
      all_goals
        by_contra hc
        push Not at hc
        obtain ⟨rfl, rfl⟩ := hc
        first
          | exact hy rfl
          | exact not_step_back h hab
    · simp only [TensorProductAlgebra.idem, mul_add, add_mul, ← map_mul]
      rw [← StendhalAlgebra.idem_mul_up_mul_idem Q _ h,
        ← StendhalAlgebra.idem_mul_down_mul_idem Q _ h]
      first
        | rw [hzero (StendhalAlgebra.down Q lam h) (Or.inl (step_ne h).symm),
            map_zero, add_zero]
        | rw [hzero (StendhalAlgebra.up Q lam h) (Or.inl (step_ne h)),
            map_zero, zero_add]
      congr 1
      simp only [← mul_assoc, StendhalAlgebra.idem_mul_idem]
      simp only [mul_assoc, StendhalAlgebra.idem_mul_idem]

variable (x : CapPlace lamPlus j ν) (g)

/-- The sum of the idempotents of the arrangements of a frame. -/
noncomputable def frameIdem : TensorProductAlgebra Q lamPlus (ν + g) :=
  ∑ᶠ s : StendhalTriple (capPair lamPlus j) g, TensorProductAlgebra.idem Q lamPlus (insertTriple x s)

variable {g}

/-- The idempotent of a frame fixes its arrangements. -/
theorem frameIdem_mul_idem (s : StendhalTriple (capPair lamPlus j) g) :
    frameIdem g Q x * TensorProductAlgebra.idem Q lamPlus (insertTriple x s) =
        TensorProductAlgebra.idem Q lamPlus (insertTriple x s) ∧
      TensorProductAlgebra.idem Q lamPlus (insertTriple x s) * frameIdem g Q x =
        TensorProductAlgebra.idem Q lamPlus (insertTriple x s) := by
  classical
  have hz : ∀ {a b : StendhalTriple (capPair lamPlus j) g}, a ≠ b →
      TensorProductAlgebra.idem Q lamPlus (insertTriple x a) *
        TensorProductAlgebra.idem Q lamPlus (insertTriple x b) = 0 := fun h => by
    rw [TensorProductAlgebra.idem, TensorProductAlgebra.idem, ← map_mul,
      StendhalAlgebra.idem_mul_idem_of_ne Q _ ((insertTriple_injective x).ne h), map_zero]
  have h1 : TensorProductAlgebra.idem Q lamPlus (insertTriple x s) *
      TensorProductAlgebra.idem Q lamPlus (insertTriple x s) =
        TensorProductAlgebra.idem Q lamPlus (insertTriple x s) := by
    rw [TensorProductAlgebra.idem, ← map_mul, StendhalAlgebra.idem_mul_idem]
  rw [frameIdem, finsum_eq_sum_of_fintype]
  exact ⟨(Finset.sum_mul _ _ _).trans ((Finset.sum_eq_single s (fun u _ hu => hz hu)
      (fun h => absurd (Finset.mem_univ s) h)).trans h1),
    (Finset.mul_sum _ _ _).trans ((Finset.sum_eq_single s (fun u _ hu => hz hu.symm)
      (fun h => absurd (Finset.mem_univ s) h)).trans h1)⟩

/-- The idempotent of a frame is idempotent. -/
theorem frameIdem_mul_self : frameIdem g Q x * frameIdem g Q x = frameIdem g Q x := by
  classical
  conv_lhs => arg 2; rw [frameIdem, finsum_eq_sum_of_fintype]
  refine (Finset.mul_sum _ _ _).trans ?_
  exact (Finset.sum_congr rfl fun s _ => (frameIdem_mul_idem Q x s).1).trans
    (finsum_eq_sum_of_fintype _).symm

/-- The class in the algebra below of the picture of a generator. -/
noncomputable def frameValue : FreeAlgebra k (Gen (capPair lamPlus j) g) →ₐ[k]
    TensorProductAlgebra Q lamPlus (ν + g) :=
  ((TensorProductAlgebra.mk Q lamPlus).comp (StendhalAlgebra.mk Q lamPlus)).comp (frameMap x)

/-- A placed generator is its picture and is fixed by the idempotent of the frame. -/
theorem insertGen_eq (y : Gen (capPair lamPlus j) g) :
    insertGen (Q := Q) x y = frameValue Q x (FreeAlgebra.ι k y) ∧
      insertGen (Q := Q) x y * frameIdem g Q x = insertGen x y ∧
      frameIdem g Q x * insertGen (Q := Q) x y = insertGen x y := by
  have he : ∀ (X : TensorProductAlgebra Q lamPlus (ν + g))
      (s t : StendhalTriple (capPair lamPlus j) g),
      (TensorProductAlgebra.idem Q lamPlus (insertTriple x t) * X *
          TensorProductAlgebra.idem Q lamPlus (insertTriple x s)) * frameIdem g Q x =
        TensorProductAlgebra.idem Q lamPlus (insertTriple x t) * X *
          TensorProductAlgebra.idem Q lamPlus (insertTriple x s) ∧
      frameIdem g Q x * (TensorProductAlgebra.idem Q lamPlus (insertTriple x t) * X *
          TensorProductAlgebra.idem Q lamPlus (insertTriple x s)) =
        TensorProductAlgebra.idem Q lamPlus (insertTriple x t) * X *
          TensorProductAlgebra.idem Q lamPlus (insertTriple x s) := fun X s t => by
    refine ⟨?_, ?_⟩
    · rw [mul_assoc, (frameIdem_mul_idem Q x s).2]
    · rw [← mul_assoc, ← mul_assoc, (frameIdem_mul_idem Q x t).1]
  rw [frameValue, AlgHom.comp_apply, frameMap, FreeAlgebra.lift_ι_apply]
  rcases y with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact ⟨rfl, (frameIdem_mul_idem Q x s).2, (frameIdem_mul_idem Q x s).1⟩
  · show dotAt Q lamPlus ((place x a : Fin _) : ℕ) * _ =
        TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.dot Q lamPlus (place x a) (insertTriple x s)) ∧ _
    refine ⟨dotAt_mul Q _, ?_⟩
    have e : dotAt Q lamPlus (x.pos + (a : ℕ)) *
        TensorProductAlgebra.idem Q lamPlus (insertTriple x s) =
        TensorProductAlgebra.idem Q lamPlus (insertTriple x s) *
          TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.dot Q lamPlus (place x a) (insertTriple x s)) *
          TensorProductAlgebra.idem Q lamPlus (insertTriple x s) := by
      refine (dotAt_mul Q (place x a)).trans ?_
      simp only [TensorProductAlgebra.idem, ← map_mul]
      rw [StendhalAlgebra.idem_mul_dot, StendhalAlgebra.dot_mul_idem]
    show dotAt Q lamPlus (x.pos + (a : ℕ)) * _ * _ = dotAt Q lamPlus (x.pos + (a : ℕ)) * _ ∧
      _ * (dotAt Q lamPlus (x.pos + (a : ℕ)) * _) = dotAt Q lamPlus (x.pos + (a : ℕ)) * _
    rw [e]
    exact he _ _ _
  · show crossAt Q lamPlus ((pair x a : Fin _) : ℕ) * _ =
        TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.cross Q lamPlus (pair x a) (insertTriple x s) (adjacent x h)) ∧ _
    refine ⟨crossAt_mul Q (adjacent x h), ?_⟩
    have e : crossAt Q lamPlus (x.pos + (a : ℕ)) *
        TensorProductAlgebra.idem Q lamPlus (insertTriple x s) =
        TensorProductAlgebra.idem Q lamPlus (insertTriple x (s.swap a)) *
          TensorProductAlgebra.mk Q lamPlus
            (StendhalAlgebra.cross Q lamPlus (pair x a) (insertTriple x s) (adjacent x h)) *
          TensorProductAlgebra.idem Q lamPlus (insertTriple x s) := by
      refine (crossAt_mul Q (adjacent x h)).trans ?_
      simp only [TensorProductAlgebra.idem, ← map_mul, insertTriple_swap]
      rw [StendhalAlgebra.idem_mul_cross, StendhalAlgebra.cross_mul_idem]
    show crossAt Q lamPlus (x.pos + (a : ℕ)) * _ * _ =
        crossAt Q lamPlus (x.pos + (a : ℕ)) * _ ∧
      _ * (crossAt Q lamPlus (x.pos + (a : ℕ)) * _) = crossAt Q lamPlus (x.pos + (a : ℕ)) * _
    rw [e]
    exact he _ _ _
  · exact ⟨(idem_redAt_idem Q (step x h)).1, he _ _ _⟩
  · exact ⟨(idem_redAt_idem Q (step x h)).2, he _ _ _⟩

/-- The map inserted below the maximum is the lift of the pictures. -/
theorem insertDiagram_eq (v : FreeAlgebra k (Gen (capPair lamPlus j) g)) :
    insertDiagram (Q := Q) x v = frameValue Q x v :=
  DFunLike.congr_fun (FreeAlgebra.hom_ext (f := insertDiagram (Q := Q) x) (g := frameValue Q x)
    (funext fun y => (FreeAlgebra.lift_ι_apply _ _).trans (insertGen_eq Q x y).1)) v

/-- Cut by the idempotent of the frame, the placed diagrams satisfy the local relations. -/
theorem insertDiagram_rel ⦃p q : FreeAlgebra k (Gen (capPair lamPlus j) g)⦄
    (h : StendhalAlgebra.Rel Q (capPair lamPlus j) g p q) :
    insertDiagram (Q := Q) x p * frameIdem g Q x = insertDiagram x q * frameIdem g Q x := by
  rw [insertDiagram_eq, insertDiagram_eq]
  rcases frameMap_rel x Q h with h | ⟨rfl, rfl⟩
  · simp only [frameValue, AlgHom.comp_apply]
    rw [StendhalAlgebra.mk_rel Q lamPlus h]
  · rw [map_one, one_mul, finsum_eq_sum_of_fintype, map_sum]
    have : ∑ s : StendhalTriple (capPair lamPlus j) g, frameValue Q x (idemF s) =
        frameIdem g Q x := by
      rw [frameIdem, finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun s _ => by
        rw [frameValue, AlgHom.comp_apply, frameMap_idemF]; rfl
    rw [this, frameIdem_mul_self]

/-- The descent: a non-unital homomorphism out of `T̃^{(μ, μ*)}` that extends the placed diagrams
cut by the idempotent of the frame. -/
theorem exists_hom_insertDiagram :
    ∃ Φ : StendhalAlgebra Q (capPair lamPlus j) g →ₙₐ[k] TensorProductAlgebra Q lamPlus (ν + g),
      ∀ v, Φ (StendhalAlgebra.mk Q _ v) = insertDiagram x v * frameIdem g Q x :=
  ⟨(KLRAlgebra.quotLift (StendhalAlgebra.Rel Q (capPair lamPlus j) g)
    (KLRAlgebra.freeCut (insertGen (Q := Q) x) (frameIdem g Q x) (frameIdem_mul_self Q x)
      fun y => by rw [(insertGen_eq Q x y).2.1, (insertGen_eq Q x y).2.2])
    (insertDiagram_rel Q x) :),
    fun v => KLRAlgebra.quotLift_mk (StendhalAlgebra.Rel Q (capPair lamPlus j) g) _ _ v⟩

variable [Fintype I] [DecidableEq I] (C : CartanDatum I) (w : List I)

omit [Fintype I] [DecidableEq I] in
/-- The arrangements between the red ends lie in the frame. -/
theorem capIdem_mul_frameIdem :
    capIdem C Q w x * frameIdem (capContent C w lamPlus j) Q x = capIdem C Q w x := by
  classical
  rw [capIdem, finsum_eq_sum_of_fintype]
  exact (Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun s _ => (frameIdem_mul_idem Q x s.1).2)

omit [Fintype I] [DecidableEq I] in
/-- Placed diagrams commute with the idempotent of the frame. -/
theorem insertDiagram_commute (v : FreeAlgebra k (Gen (capPair lamPlus j) g)) :
    insertDiagram (Q := Q) x v * frameIdem g Q x = frameIdem g Q x * insertDiagram x v := by
  induction v using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | grade1 y =>
    rw [insertDiagram, FreeAlgebra.lift_ι_apply, (insertGen_eq Q x y).2.1,
      (insertGen_eq Q x y).2.2]
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]

omit [Fintype I] [DecidableEq I] in
/-- Below a cap a placed diagram depends only on its class modulo the local relations. -/
theorem capTensor_insertDiagram_congr (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (v v' : FreeAlgebra k (Gen (capPair lamPlus j) (capContent C w lamPlus j)))
    (h : StendhalAlgebra.mk Q _ v = StendhalAlgebra.mk Q _ v') :
    capTensor C Q w a x (insertDiagram x v) = capTensor C Q w a x (insertDiagram x v') := by
  obtain ⟨Φ, hΦ⟩ := exists_hom_insertDiagram Q x (g := capContent C w lamPlus j)
  have key : ∀ u, capIdem C Q w x * insertDiagram x u =
      capIdem C Q w x * Φ (StendhalAlgebra.mk Q _ u) := fun u => by
    rw [hΦ, insertDiagram_commute, ← mul_assoc, capIdem_mul_frameIdem]
  rw [capTensor, capTensor, key, key, h]

end Algebra

end FloerLinks.Webster.InsertDescent
