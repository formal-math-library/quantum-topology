import Canon.Lemmas.FurtherTheory.Webster.BoxMiddle
import Canon.Lemmas.KhovanovStudies.WebsterCapDegree.Passes
import Canon.Lemmas.KhovanovStudies.WebsterCupWord.Congruence
import Canon.Lemmas.KLR.TensorProductFlip

/-!
# The diagrams of the box of a cap pass the diagrams outside it

Let all strands that leave the maximum of a cap stand between its red ends. A diagram of these
strands, placed below the maximum, is apart from the dots and crossings of the other strands, so it
commutes with them.

## Main definitions

* `FurtherTheory.Webster.frameHom`: the diagrams below the maximum, with the other strands straight.
* `FurtherTheory.Webster.belowHom`: those between the red ends.

## Main results

* `FurtherTheory.Webster.dotAt_mul_belowHom`, `FurtherTheory.Webster.crossAt_mul_belowHom`,
  `FurtherTheory.Webster.redAt_mul_belowHom`: they pass the diagrams outside the cap.
-/

universe u v

open scoped TensorProduct

namespace FurtherTheory.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup KhovanovStudies.WebsterCupWord
open KhovanovStudies.WebsterCapDegree FloerLinks.Webster.InsertDescent
open KLRAlgebra (Seq lo hi)

variable {I : Type u} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}
  {ν g : Multiset I}

section Places

/-- Exchanging two neighbours between the red ends exchanges them below the cap. -/
theorem insertTriple_between_swap (x : CapPlace lamPlus j ν) (s : Seq g)
    (b : Fin (Multiset.card g - 1)) :
    insertTriple x (between lamPlus j (s.swap b)) =
      (insertTriple x (between lamPlus j s)).swap (pair x b) :=
  insertTriple_swap x (between lamPlus j s) b

variable {x y : CapPlace lamPlus j ν}

/-- Different places of the maximum below one arrangement give different arrangements below. -/
theorem insertTriple_between_ne (h : x.triple = y.triple) (hxy : x ≠ y) (s t : Seq g) :
    insertTriple x (between lamPlus j s) ≠ insertTriple y (between lamPlus j t) := fun e => by
  refine hxy (Subtype.ext (Prod.ext h (Fin.ext ?_)))
  have h1 := congrArg (fun u : StendhalTriple lamPlus (ν + g) => (u.kappa (redEnd j 0) : ℕ)) e
  simp only [kappa_redEnd] at h1
  exact Nat.add_right_cancel h1

variable (x) in
/-- The place below the cap of a strand above it. -/
def outer (a : Fin (Multiset.card ν)) : Fin (Multiset.card (ν + g)) :=
  ⟨outerPlace x g a, outerPlace_lt x a⟩

/-- Different strands above the cap have different places below it. -/
theorem outer_injective : Function.Injective (outer (g := g) x) := fun a b h => by
  have h := congrArg Fin.val h
  change outerPlace x g a = outerPlace x g b at h
  simp only [outerPlace] at h
  refine Fin.ext ?_
  split_ifs at h <;> omega

/-- A strand below the cap leaves its maximum or comes from above. -/
theorem exists_place_or_outer (x : CapPlace lamPlus j ν) (c : Fin (Multiset.card (ν + g))) :
    (∃ e : Fin (Multiset.card g), c = place x e) ∨ ∃ a, c = outer x a := by
  have hc := lt_of_lt_of_eq c.isLt (Multiset.card_add ν g)
  have hp := pos_le x
  by_cases h1 : (c : ℕ) < x.pos
  · exact .inr ⟨⟨c, by omega⟩, Fin.ext (by simp [outer, outerPlace, h1])⟩
  by_cases h2 : (c : ℕ) < x.pos + Multiset.card g
  · exact .inl ⟨⟨c - x.pos, by omega⟩, Fin.ext (by show (c : ℕ) = x.pos + (c - x.pos); omega)⟩
  · refine .inr ⟨⟨c - Multiset.card g, by omega⟩, Fin.ext ?_⟩
    show (c : ℕ) = if _ then _ else _
    rw [if_neg (by simp only; omega)]
    simp only
    omega

/-- A strand from the maximum is not one from above. -/
theorem place_ne_outer (e : Fin (Multiset.card g)) (a : Fin (Multiset.card ν)) :
    place x e ≠ outer x a := fun h => by
  have h := congrArg Fin.val h
  change x.pos + (e : ℕ) = outerPlace x g a at h
  have := e.isLt
  simp only [outerPlace] at h
  split_ifs at h <;> omega

variable (x) in
/-- The place below the cap of two neighbouring strands above it. -/
def outerPair (b : Fin (Multiset.card ν - 1)) : Fin (Multiset.card (ν + g) - 1) :=
  ⟨outerPlace x g b, by
    have h := b.isLt
    rw [Multiset.card_add, outerPlace]
    split_ifs <;> omega⟩

variable {b : Fin (Multiset.card ν - 1)}

/-- The left one of two neighbours. -/
theorem lo_outerPair : lo (outerPair (g := g) x b) = outer x (lo b) :=
  rfl

/-- The right one of two neighbours on one side of the maximum. -/
theorem hi_outerPair (hb : x.SameSide b) :
    hi (outerPair (g := g) x b) = outer x (hi b) := by
  refine Fin.ext ?_
  show outerPlace x g b + 1 = outerPlace x g (b + 1)
  have hne : (b : ℕ) + 1 ≠ x.pos := hb
  simp only [outerPlace]
  split_ifs <;> omega

/-- Exchanging two neighbours above the cap exchanges them below it. -/
theorem insertTriple_outer_swap (hb : x.SameSide b) (hy : y.triple = x.triple.swap b)
    (hpos : y.pos = x.pos) (s : StendhalTriple (capPair lamPlus j) g) :
    insertTriple y s = (insertTriple x s).swap (outerPair x b) := by
  have hk : y.triple.kappa = x.triple.kappa := by rw [hy]
  refine StendhalTriple.ext (Subtype.ext (funext fun c => ?_))
    (OrderHom.ext _ _ (funext fun r => Fin.ext ?_))
  · show (insertTriple y s).seq c =
      (insertTriple x s).seq (Equiv.swap (lo (outerPair x b)) (hi (outerPair x b)) c)
    rw [lo_outerPair, hi_outerPair hb]
    rcases exists_place_or_outer x c with ⟨e, rfl⟩ | ⟨a, rfl⟩
    · rw [Equiv.swap_apply_of_ne_of_ne (place_ne_outer _ _) (place_ne_outer _ _), seq_place,
        show place x e = place y e from Fin.ext (by show x.pos + _ = y.pos + _; rw [hpos]),
        seq_place]
    · rw [← outer_injective.map_swap, seq_outerPlace x s rfl, seq_outerPlace y s (b := a)
        (by show outerPlace x g a = outerPlace y g a; rw [outerPlace, outerPlace, hpos]), hy]
      rfl
  · show insertKappa y s r = insertKappa x s r
    simp only [insertKappa, hk, hpos]

/-- Neighbours above the cap, on one side of its maximum, are neighbours below it. -/
theorem adjacent_outerPair (hb : x.SameSide b) (h : x.triple.Adjacent b)
    (s : StendhalTriple (capPair lamPlus j) g) :
    (insertTriple x s).Adjacent (outerPair x b) := fun r => by
  have hne : (b : ℕ) + 1 ≠ x.pos := hb
  show insertKappa x s r ≠ outerPlace x g b + 1
  simp only [insertKappa, outerPlace]
  by_cases h1 : (r : ℕ) < j
  · have h2 : (x.triple.kappa ⟨r, by omega⟩ : ℕ) ≤ x.pos := (x.2 ⟨r, by omega⟩).1 h1
    have h3 : (x.triple.kappa ⟨r, by omega⟩ : ℕ) ≠ b + 1 := h ⟨r, by omega⟩
    rw [dif_pos h1]
    split_ifs <;> omega
  · rw [dif_neg h1]
    by_cases h2 : (r : ℕ) ≤ j + 1
    · have h3 := (s.kappa ⟨r - j, by omega⟩).isLt
      rw [dif_pos h2]
      split_ifs <;> omega
    · have h3 : x.pos ≤ (x.triple.kappa ⟨r - 2, by omega⟩ : ℕ) :=
        (x.2 ⟨r - 2, by omega⟩).2 (by simp only; omega)
      have h4 : (x.triple.kappa ⟨r - 2, by omega⟩ : ℕ) ≠ b + 1 := h ⟨r - 2, by omega⟩
      rw [dif_neg h2]
      split_ifs <;> omega

/-- A step of a red strand above the cap is one below it. -/
theorem step_gapSkip {m : Fin l} (h : x.triple.Step m y.triple) (hpos : y.pos = x.pos)
    (s : StendhalTriple (capPair lamPlus j) g) :
    (insertTriple x s).Step (gapSkip j m) (insertTriple y s) := by
  have hsucc : (y.triple.kappa m : ℕ) = (x.triple.kappa m : ℕ) + 1 := h.2.1
  refine ⟨Subtype.ext (funext fun c => ?_), ?_, fun r hr => Fin.ext ?_⟩
  · show (insertTriple y s).seq c = (insertTriple x s).seq c
    refine Option.some_injective _ ?_
    rw [getElem?_seq, getElem?_seq, insertList, insertList, h.1, hpos]
  · show insertKappa y s (gapSkip j m) = insertKappa x s (gapSkip j m) + 1
    simp only [insertKappa]
    rcases lt_or_ge (m : ℕ) j with hm | hm
    · have h2 : (gapSkip j m : ℕ) = m := by rw [gapSkip_val, if_pos hm]
      rw [dif_pos (by omega), dif_pos (by omega)]
      simp only [h2, Fin.eta, hsucc]
    · have h2 : (gapSkip j m : ℕ) = m + 2 := by rw [gapSkip_val, if_neg (by omega)]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      simp only [h2, Nat.add_sub_cancel, Fin.eta, hsucc]
      omega
  · show insertKappa y s r = insertKappa x s r
    have hr' : (r : ℕ) ≠ gapSkip j m := fun e => hr (Fin.ext e)
    rw [gapSkip_val] at hr'
    simp only [insertKappa, hpos]
    by_cases h1 : (r : ℕ) < j
    · rw [dif_pos h1, dif_pos h1]
      refine congrArg Fin.val (h.2.2 _ fun e => hr' ?_)
      rw [← e, if_pos h1]
    · rw [dif_neg h1, dif_neg h1]
      by_cases h2 : (r : ℕ) ≤ j + 1
      · rw [dif_pos h2, dif_pos h2]
      · rw [dif_neg h2, dif_neg h2]
        refine congrArg (fun t : Fin _ => (t : ℕ) + _) (h.2.2 _ fun e => hr' ?_)
        rw [← e, if_neg (by simp only; omega)]
        simp only
        omega

/-- A step outside the cap leads to no other arrangement of its strands. -/
theorem not_step_gapSkip {m : Fin l} (h : x.triple.Step m y.triple) (hpos : y.pos = x.pos)
    {s t : StendhalTriple (capPair lamPlus j) g} (hst : s ≠ t) :
    ¬(insertTriple x s).Step (gapSkip j m) (insertTriple y t) ∧
      ¬(insertTriple y t).Step (gapSkip j m) (insertTriple x s) := by
  refine ⟨fun e => hst (insertTriple_injective y ((step_gapSkip h hpos s).unique e)), fun e => ?_⟩
  have h1 : insertKappa x s (gapSkip j m) = insertKappa y t (gapSkip j m) + 1 := e.2.1
  have h2 : insertKappa y t (gapSkip j m) = insertKappa x t (gapSkip j m) + 1 :=
    (step_gapSkip h hpos t).2.1
  have h3 : insertKappa x s (gapSkip j m) = insertKappa x t (gapSkip j m) := by
    have h4 := gapSkip_val j m
    simp only [insertKappa]
    rcases lt_or_ge (m : ℕ) j with hm | hm
    · rw [if_pos hm] at h4
      rw [dif_pos (by omega), dif_pos (by omega)]
    · rw [if_neg (by omega)] at h4
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  omega

end Places

variable {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}

section Algebra

/-- The dots at one arrangement, from below. -/
theorem idem_mul_dotAt {n : ℕ} {lam : Fin n → I → ℕ} {μ : Multiset I} (a : Fin (Multiset.card μ))
    (s : StendhalTriple lam μ) :
    TensorProductAlgebra.idem Q lam s * dotAt Q lam (a : ℕ) =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam a s) := by
  classical
  rw [dotAt, dif_pos a.isLt, finsum_eq_sum_of_fintype]
  refine (Finset.mul_sum _ _ _).trans ((Finset.sum_eq_single s (fun u _ hu => ?_)
    (fun h => absurd (Finset.mem_univ s) h)).trans ?_)
  · rw [← StendhalAlgebra.idem_mul_dot Q _ _ u, TensorProductAlgebra.idem, ← map_mul, ← mul_assoc,
      StendhalAlgebra.idem_mul_idem_of_ne Q _ hu.symm, zero_mul, map_zero]
  · rw [TensorProductAlgebra.idem, ← map_mul]
    exact congrArg _ (StendhalAlgebra.idem_mul_dot Q _ _ _)

/-- The crossings at one arrangement, from below. -/
theorem idem_mul_crossAt {n : ℕ} {lam : Fin n → I → ℕ} {μ : Multiset I}
    {a : Fin (Multiset.card μ - 1)} {s : StendhalTriple lam μ} (h : s.Adjacent a) :
    TensorProductAlgebra.idem Q lam (s.swap a) * crossAt Q lam (a : ℕ) =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a s h) := by
  classical
  rw [crossAt, dif_pos a.isLt, finsum_eq_sum_of_fintype]
  refine (Finset.mul_sum _ _ _).trans ((Finset.sum_eq_single ⟨s, h⟩ (fun u _ hu => ?_)
    (fun h' => absurd (Finset.mem_univ _) h')).trans ?_)
  · have hne : s.swap a ≠ u.1.swap a := fun e => hu (Subtype.ext (by
      have h1 := congrArg (StendhalTriple.swap a) e
      simp only [StendhalTriple.swap, Seq.swap_swap] at h1
      exact h1.symm))
    rw [← StendhalAlgebra.idem_mul_cross Q lam _ u.1 u.2, TensorProductAlgebra.idem, ← map_mul,
      ← mul_assoc, StendhalAlgebra.idem_mul_idem_of_ne Q _ hne, zero_mul, map_zero]
  · rw [TensorProductAlgebra.idem, ← map_mul]
    exact congrArg _ (StendhalAlgebra.idem_mul_cross Q lam _ s h)

variable (x y : CapPlace lamPlus j ν) (s : Seq g)

/-- If only one arrangement between the red ends is met on the left, it is all that is left. -/
theorem idemBelow_mul_mul (p : CapPlace lamPlus j ν) (s : Seq g)
    (Z : TensorProductAlgebra Q lamPlus (ν + g))
    (h : ∀ t, t ≠ between lamPlus j s →
      TensorProductAlgebra.idem Q lamPlus (insertTriple p t) * Z = 0) :
    idemBelow Q p g * Z =
      TensorProductAlgebra.idem Q lamPlus (insertTriple p (between lamPlus j s)) * Z := by
  classical
  let s' : {s : StendhalTriple (capPair lamPlus j) g //
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card g} := ⟨between lamPlus j s, rfl, rfl⟩
  rw [idemBelow, finsum_eq_sum_of_fintype]
  exact (Finset.sum_mul _ _ _).trans (Finset.sum_eq_single s'
    (fun t _ ht => h t.1 fun e => ht (Subtype.ext e)) fun h => absurd (Finset.mem_univ _) h)

/-- The same on the right. -/
theorem mul_mul_idemBelow (p : CapPlace lamPlus j ν) (s : Seq g)
    (Z : TensorProductAlgebra Q lamPlus (ν + g))
    (h : ∀ t, t ≠ between lamPlus j s →
      Z * TensorProductAlgebra.idem Q lamPlus (insertTriple p t) = 0) :
    Z * idemBelow Q p g =
      Z * TensorProductAlgebra.idem Q lamPlus (insertTriple p (between lamPlus j s)) := by
  classical
  let s' : {s : StendhalTriple (capPair lamPlus j) g //
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card g} := ⟨between lamPlus j s, rfl, rfl⟩
  rw [idemBelow, finsum_eq_sum_of_fintype]
  exact (Finset.mul_sum _ _ _).trans (Finset.sum_eq_single s'
    (fun t _ ht => h t.1 fun e => ht (Subtype.ext e)) fun h => absurd (Finset.mem_univ _) h)

/-- The arrangements between the red ends contain each such arrangement. -/
theorem idemBelow_mul_idem :
    idemBelow Q x g * TensorProductAlgebra.idem Q lamPlus (insertTriple x (between lamPlus j s)) =
        TensorProductAlgebra.idem Q lamPlus (insertTriple x (between lamPlus j s)) ∧
      TensorProductAlgebra.idem Q lamPlus (insertTriple x (between lamPlus j s)) * idemBelow Q x g =
        TensorProductAlgebra.idem Q lamPlus (insertTriple x (between lamPlus j s)) := by
  have hne : ∀ {t}, t ≠ between lamPlus j s →
      insertTriple x t ≠ insertTriple x (between lamPlus j s) := (insertTriple_injective x).ne
  exact ⟨(idemBelow_mul_mul x s _ fun t ht =>
      TensorProductAlgebra.idem_mul_idem_of_ne Q _ (hne ht)).trans
        (TensorProductAlgebra.idem_mul_idem Q _ _),
    (mul_mul_idemBelow x s _ fun t ht =>
      TensorProductAlgebra.idem_mul_idem_of_ne Q _ (hne ht).symm).trans
        (TensorProductAlgebra.idem_mul_idem Q _ _)⟩

variable {x y}

/-- Below one arrangement the maxima at different places have different arrangements. -/
theorem idemBelow_mul_idemBelow_of_ne (h : x.triple = y.triple) (hxy : x ≠ y) :
    idemBelow Q x g * idemBelow Q y g = 0 := by
  classical
  rw [idemBelow, idemBelow, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine (Finset.sum_mul _ _ _).trans (Finset.sum_eq_zero fun u _ => ?_)
  refine (Finset.mul_sum _ _ _).trans (Finset.sum_eq_zero fun v _ => ?_)
  rw [eq_between u.2.1 u.2.2, eq_between v.2.1 v.2.2]
  exact TensorProductAlgebra.idem_mul_idem_of_ne Q _ (insertTriple_between_ne h hxy _ _)

end Algebra

section Below

variable (x : CapPlace lamPlus j ν)

variable (Q) in
/-- The diagrams below the maximum at `x`, with the other strands straight. -/
noncomputable def frameHom :
    StendhalAlgebra Q (capPair lamPlus j) g →ₙₐ[k] TensorProductAlgebra Q lamPlus (ν + g) :=
  (exists_hom_insertDiagram Q x).choose

/-- It places a diagram as the algebra map of the bimodule of a coevaluation does. -/
theorem frameHom_mk (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) g)) :
    frameHom Q x (StendhalAlgebra.mk Q _ v) = insertDiagram x v * frameIdem g Q x :=
  (exists_hom_insertDiagram Q x).choose_spec v

/-- The generating diagrams. -/
theorem frameHom_ι (y : StendhalAlgebra.Gen (capPair lamPlus j) g) :
    frameHom Q x (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k y)) =
      TensorProductAlgebra.mk Q lamPlus (StendhalAlgebra.mk Q lamPlus
        (FreeAlgebra.ι k (frameGen x y))) := by
  rw [frameHom_mk, insertDiagram, FreeAlgebra.lift_ι_apply, (insertGen_eq Q x y).2.1,
    (insertGen_eq Q x y).1, frameValue, AlgHom.comp_apply, frameMap, FreeAlgebra.lift_ι_apply]
  rfl

variable (Q) in
/-- The diagrams of `R(g)` below the maximum at `x`, between its red ends. -/
noncomputable def belowHom : KLRAlgebra Q g →ₙₐ[k] TensorProductAlgebra Q lamPlus (ν + g) :=
  (frameHom Q x).comp (betweenHom lamPlus j g Q)

/-- The straight diagram of a sequence. -/
theorem belowHom_idem (s : Seq g) : belowHom Q x (KLRAlgebra.idem Q s) =
    TensorProductAlgebra.idem Q lamPlus (insertTriple x (between lamPlus j s)) :=
  (congrArg _ (betweenHom_idem s)).trans (frameHom_ι x _)

/-- A dot. -/
theorem belowHom_dot (a : Fin (Multiset.card g)) (s : Seq g) :
    belowHom Q x (KLRAlgebra.dot Q a s) = TensorProductAlgebra.mk Q lamPlus
      (StendhalAlgebra.dot Q lamPlus (place x a) (insertTriple x (between lamPlus j s))) :=
  (congrArg _ (betweenHom_dot a s)).trans (frameHom_ι x _)

/-- A crossing. -/
theorem belowHom_cross (b : Fin (Multiset.card g - 1)) (s : Seq g) :
    belowHom Q x (KLRAlgebra.cross Q b s) = TensorProductAlgebra.mk Q lamPlus
      (StendhalAlgebra.cross Q lamPlus (pair x b) (insertTriple x (between lamPlus j s))
        (adjacent x (adjacent_between s b))) :=
  (congrArg _ (betweenHom_cross b s)).trans (frameHom_ι x _)

/-- The unit goes to the arrangements between the red ends. -/
theorem belowHom_one : belowHom Q x 1 = idemBelow Q x g := by
  classical
  rw [← KLRAlgebra.sum_idem Q, map_sum]
  simp only [belowHom_idem]
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_eq_of_bijective (fun s => ⟨between lamPlus j s, rfl, rfl⟩)
    ⟨fun s t h => congrArg (fun u => u.1.seq) h,
      fun s => ⟨s.1.seq, Subtype.ext (eq_between s.2.1 s.2.2).symm⟩⟩ fun _ => rfl

/-- The diagrams end between the red ends. -/
theorem idemBelow_mul_belowHom (r : KLRAlgebra Q g) :
    idemBelow Q x g * belowHom Q x r = belowHom Q x r := by
  rw [← belowHom_one, ← map_mul, one_mul]

/-- The diagrams start between the red ends. -/
theorem belowHom_mul_idemBelow (r : KLRAlgebra Q g) :
    belowHom Q x r * idemBelow Q x g = belowHom Q x r := by
  rw [← belowHom_one, ← map_mul, mul_one]

end Below

section Passing

variable {x y : CapPlace lamPlus j ν}

/-- An element passes all diagrams of the box if it passes the dots and crossings. -/
theorem mul_belowHom {Z : TensorProductAlgebra Q lamPlus (ν + g)}
    (F : Seq g → StendhalAlgebra Q lamPlus (ν + g))
    (h1 : ∀ s, idemBelow Q y g *
      (Z * TensorProductAlgebra.idem Q _ (insertTriple x (between lamPlus j s))) =
        TensorProductAlgebra.mk Q _ (F s))
    (h2 : ∀ s, TensorProductAlgebra.idem Q _ (insertTriple y (between lamPlus j s)) * Z *
      idemBelow Q x g = TensorProductAlgebra.mk Q _ (F s))
    (hdot : ∀ a s, F s *
        StendhalAlgebra.dot Q _ (place x a) (insertTriple x (between lamPlus j s)) =
      StendhalAlgebra.dot Q _ (place y a) (insertTriple y (between lamPlus j s)) * F s)
    (hcross : ∀ b s, F (s.swap b) *
        StendhalAlgebra.cross Q _ (pair x b) (insertTriple x (between lamPlus j s))
          (adjacent x (adjacent_between s b)) =
      StendhalAlgebra.cross Q _ (pair y b) (insertTriple y (between lamPlus j s))
        (adjacent y (adjacent_between s b)) * F s) (r : KLRAlgebra Q g) :
    idemBelow Q y g * (Z * belowHom Q x r) = belowHom Q y r * Z * idemBelow Q x g := by
  have key : ∀ {t : KLRAlgebra Q g} {s s' : Seq g}, KLRAlgebra.idem Q s' * t = t →
      t * KLRAlgebra.idem Q s = t → TensorProductAlgebra.mk Q _ (F s') * belowHom Q x t =
        belowHom Q y t * TensorProductAlgebra.mk Q _ (F s) →
      idemBelow Q y g * (Z * belowHom Q x t) = belowHom Q y t * Z * idemBelow Q x g := by
    intro t s s' h h' e
    conv_lhs => rw [← h, map_mul, belowHom_idem, ← mul_assoc Z, ← mul_assoc, h1, e]
    conv_rhs => rw [← h', map_mul, belowHom_idem, mul_assoc, mul_assoc, ← mul_assoc _ Z, h2]
  obtain ⟨p, rfl⟩ := KLRAlgebra.mk_surjective Q r
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, belowHom_one,
      belowHom_one, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_assoc]
  | grade1 q =>
    rcases q with s | ⟨a, s⟩ | ⟨b, s⟩
    · refine (congrArg (fun t => idemBelow Q y g * (Z * t)) (belowHom_idem x s)).trans ((h1 s).trans
        ((h2 s).symm.trans (congrArg (fun t => t * Z * idemBelow Q x g) (belowHom_idem y s)).symm))
    · exact key (t := KLRAlgebra.dot Q a s) (KLRAlgebra.idem_mul_dot Q a s)
        (KLRAlgebra.dot_mul_idem Q a s) (by
          rw [belowHom_dot, belowHom_dot, ← map_mul, hdot, map_mul])
    · exact key (t := KLRAlgebra.cross Q b s) (KLRAlgebra.idem_mul_cross Q b s)
        (KLRAlgebra.cross_mul_idem Q b s) (by
          rw [belowHom_cross, belowHom_cross, ← map_mul, hcross, map_mul])
  | add p q hp hq => rw [map_add, map_add, map_add, mul_add, mul_add, hp, hq, add_mul, add_mul]
  | mul p q hp hq =>
    rw [map_mul, map_mul, ← mul_assoc Z, ← mul_assoc, hp, mul_assoc, idemBelow_mul_belowHom,
      ← belowHom_mul_idemBelow y (KLRAlgebra.mk Q p), mul_assoc, mul_assoc, hq, map_mul]
    simp only [← mul_assoc]

/-- A dot outside the cap passes the diagrams of the box. -/
theorem dotAt_mul_belowHom (a : Fin (Multiset.card ν)) (r : KLRAlgebra Q g) :
    idemBelow Q x g * (dotAt Q lamPlus (outerPlace x g a) * belowHom Q x r) =
      belowHom Q x r * dotAt Q lamPlus (outerPlace x g a) * idemBelow Q x g := by
  refine mul_belowHom
    (fun s => StendhalAlgebra.dot Q _ (outer x a) (insertTriple x (between lamPlus j s)))
    (fun s => ?_) (fun s => ?_) (fun b s => StendhalAlgebra.dot_mul_dot_comm Q _ _ _ _)
    (fun b s => ?_) r
  · refine (congrArg _ (dotAt_mul Q (outer x a))).trans ?_
    rw [← StendhalAlgebra.idem_mul_dot, map_mul, ← mul_assoc]
    exact congrArg (· * _) (idemBelow_mul_idem x s).1
  · refine (congrArg (· * _) (idem_mul_dotAt (outer x a) _)).trans ?_
    rw [← StendhalAlgebra.dot_mul_idem, map_mul, mul_assoc]
    exact congrArg _ (idemBelow_mul_idem x s).2
  · rw [StendhalAlgebra.cross_mul_dot_far Q _ _ _
      (fun e => place_ne_outer (lo b) a (e.trans (lo_pair x b)).symm)
      (fun e => place_ne_outer (hi b) a (e.trans (hi_pair x b)).symm), insertTriple_between_swap]

/-- A crossing outside the cap, on one side of its maximum, passes the diagrams of the box. -/
theorem crossAt_mul_belowHom {a : Fin (Multiset.card ν - 1)} (ha : x.SameSide a)
    (h : x.triple.Adjacent a) (hy : y.triple = x.triple.swap a) (hpos : y.pos = x.pos)
    (r : KLRAlgebra Q g) :
    idemBelow Q y g * (crossAt Q lamPlus (outerPlace x g a) * belowHom Q x r) =
      belowHom Q y r * crossAt Q lamPlus (outerPlace x g a) * idemBelow Q x g := by
  have hadj : ∀ u : StendhalTriple (capPair lamPlus j) g,
      (insertTriple x u).Adjacent (outerPair x a) := adjacent_outerPair ha h
  refine mul_belowHom
    (fun s => StendhalAlgebra.cross Q _ (outerPair x a) (insertTriple x (between lamPlus j s))
      (hadj _))
    (fun s => ?_) (fun s => ?_) (fun b s => ?_) (fun b s => ?_) r
  · refine (congrArg _ (crossAt_mul Q (hadj _))).trans ?_
    rw [← StendhalAlgebra.idem_mul_cross, map_mul, ← mul_assoc,
      ← insertTriple_outer_swap ha hy hpos]
    exact congrArg (· * _) (idemBelow_mul_idem y s).1
  · rw [insertTriple_outer_swap ha hy hpos]
    refine (congrArg (· * _) (idem_mul_crossAt (hadj _))).trans ?_
    rw [← StendhalAlgebra.cross_mul_idem, map_mul, mul_assoc]
    exact congrArg _ (idemBelow_mul_idem x s).2
  · rw [StendhalAlgebra.cross_mul_dot_far Q _ _ _ (place_ne_outer b (lo a))
      (fun e => place_ne_outer b (hi a) (e.trans (hi_outerPair ha))),
      ← insertTriple_outer_swap ha hy hpos,
      show place x b = place y b from Fin.ext (congrArg (· + (b : ℕ)) hpos.symm)]
  · have e : ∀ {c c' : Fin (Multiset.card (ν + g) - 1)} {t t' : StendhalTriple lamPlus (ν + g)}
        (hc : c = c') (ht : t = t') (hadj : t.Adjacent c),
        StendhalAlgebra.cross Q lamPlus c t hadj =
          StendhalAlgebra.cross Q lamPlus c' t' (hc ▸ ht ▸ hadj) := by
      rintro c _ t _ rfl rfl _
      rfl
    rw [e rfl (insertTriple_between_swap x s b) (hadj _),
      e (Fin.ext (congrArg (· + (b : ℕ)) hpos) : pair y b = pair x b)
        (insertTriple_outer_swap ha hy hpos _) (adjacent y (adjacent_between s b))]
    refine StendhalAlgebra.cross_mul_cross_far Q lamPlus _ _ _ (fun e => ?_) (fun e => ?_)
      fun e => ?_
    · exact place_ne_outer (lo b) (lo a) (congrArg lo e).symm
    · rw [hi_outerPair ha] at e
      exact place_ne_outer (lo b) (hi a) e.symm
    · rw [hi_pair] at e
      exact place_ne_outer (hi b) (lo a) e

/-- A crossing of a red strand outside the cap passes the diagrams of the box, in both
directions. -/
theorem redAt_mul_belowHom {m : Fin l} (h : x.triple.Step m y.triple) (hpos : y.pos = x.pos)
    (r : KLRAlgebra Q g) :
    idemBelow Q y g * (redAt Q lamPlus (gapSkip j m) * belowHom Q x r) =
        belowHom Q y r * redAt Q lamPlus (gapSkip j m) * idemBelow Q x g ∧
      idemBelow Q x g * (redAt Q lamPlus (gapSkip j m) * belowHom Q y r) =
        belowHom Q x r * redAt Q lamPlus (gapSkip j m) * idemBelow Q y g := by
  have hstep := fun s : Seq g => step_gapSkip h hpos (between lamPlus j s)
  have hplace : ∀ a : Fin (Multiset.card g), place x a = place y a := fun a =>
    Fin.ext (congrArg (· + (a : ℕ)) hpos.symm)
  have hpair : ∀ b : Fin (Multiset.card g - 1), pair y b = pair x b := fun b =>
    Fin.ext (congrArg (· + (b : ℕ)) hpos)
  -- only one arrangement is reached
  have hz : ∀ {s t : StendhalTriple (capPair lamPlus j) g}, s ≠ t →
      TensorProductAlgebra.idem Q lamPlus (insertTriple x s) * redAt Q lamPlus (gapSkip j m) *
          TensorProductAlgebra.idem Q lamPlus (insertTriple y t) = 0 ∧
        TensorProductAlgebra.idem Q lamPlus (insertTriple y t) * redAt Q lamPlus (gapSkip j m) *
          TensorProductAlgebra.idem Q lamPlus (insertTriple x s) = 0 := fun hst =>
    ⟨idem_redAt_idem_eq_zero (not_step_gapSkip h hpos hst).2 (not_step_gapSkip h hpos hst).1,
      idem_redAt_idem_eq_zero (not_step_gapSkip h hpos hst).1 (not_step_gapSkip h hpos hst).2⟩
  have e : ∀ {c c' : Fin (Multiset.card (ν + g) - 1)} {t : StendhalTriple lamPlus (ν + g)}
      (hc : c = c') (hadj : t.Adjacent c),
      StendhalAlgebra.cross Q lamPlus c t hadj =
        StendhalAlgebra.cross Q lamPlus c' t (hc ▸ hadj) := by
    rintro c _ t rfl _
    rfl
  constructor
  · refine mul_belowHom (fun s => StendhalAlgebra.up Q _ (hstep s)) (fun s => ?_) (fun s => ?_)
      (fun a s => ?_) (fun b s => ?_) r
    · rw [idemBelow_mul_mul y s _ fun t ht => by rw [← mul_assoc]; exact (hz ht.symm).2,
        ← mul_assoc]
      exact (idem_redAt_idem Q (hstep s)).1
    · rw [mul_mul_idemBelow x s _ fun t ht => (hz ht).2]
      exact (idem_redAt_idem Q (hstep s)).1
    · rw [StendhalAlgebra.up_mul_dot, hplace]
    · rw [e (hpair b), StendhalAlgebra.cross_mul_up Q lamPlus (pair x b) (hstep s)
        (adjacent x (adjacent_between s b)), StendhalAlgebra.up_cast Q lamPlus
          (insertTriple_between_swap x s b) ((insertTriple_between_swap y s b).trans
            (by rw [hpair])) (hstep (s.swap b))]
  · refine mul_belowHom (fun s => StendhalAlgebra.down Q _ (hstep s)) (fun s => ?_) (fun s => ?_)
      (fun a s => ?_) (fun b s => ?_) r
    · rw [idemBelow_mul_mul x s _ fun t ht => by rw [← mul_assoc]; exact (hz ht).1, ← mul_assoc]
      exact (idem_redAt_idem Q (hstep s)).2
    · rw [mul_mul_idemBelow y s _ fun t ht => (hz ht.symm).1]
      exact (idem_redAt_idem Q (hstep s)).2
    · rw [StendhalAlgebra.down_mul_dot, hplace]
    · rw [e (hpair b), StendhalAlgebra.cross_mul_down Q lamPlus (pair x b) (hstep s)
        (adjacent x (adjacent_between s b)), StendhalAlgebra.down_cast Q lamPlus
          (insertTriple_between_swap x s b) ((insertTriple_between_swap y s b).trans
            (by rw [hpair])) (hstep (s.swap b))]

end Passing

end FurtherTheory.Webster
