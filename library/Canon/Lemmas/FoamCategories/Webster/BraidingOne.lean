import Canon.Lemmas.KLR.BraidingBimoduleGrading
import Canon.Lemmas.KLR.TensorProductAlgebra
import Canon.Lemmas.KLR.StendhalNeighbours

/-!
# The bimodule of the identity permutation

For the identity permutation the bimodule `B_w` of diagrams with crossing red strands is the
tensor product algebra: a list of pieces without red crossings is evaluated as the product of
its pieces, and conversely an element of `T^λ` acts on the straight strands.

* `FoamCat.Webster.braidingOneEquiv`: `B_1` is `T^λ`.
-/

universe u v

open scoped TensorProduct

namespace FoamCat.Webster

open KLR KLR.StendhalAlgebra KLR.WStendhalDiagram
open KLRAlgebra (lo hi)

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ} (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The quotient map from words in the generating diagrams onto `T^λ`. -/
noncomputable def wordVal : FreeAlgebra k (Gen lam ν) →ₐ[k] TensorProductAlgebra Q lam ν :=
  (TensorProductAlgebra.mk Q lam).comp (StendhalAlgebra.mk Q lam)

open Classical in
/-- The value in `T^λ` of a piece: zero for red crossings and for pieces that are no local
pictures. -/
noncomputable def pieceVal : WStendhalDiagram.Piece lam ν → TensorProductAlgebra Q lam ν :=
  Sum.elim
    (Sum.elim (fun x => wordVal Q lam (dotF x.1 x.2))
      (Sum.elim (fun x => if h : x.2.Adjacent x.1 then wordVal Q lam (crossF x.1 x.2 h) else 0)
        (Sum.elim (fun x => if h : x.2.1.Step x.1 x.2.2 then wordVal Q lam (upF h) else 0)
          fun x => if h : x.2.1.Step x.1 x.2.2 then wordVal Q lam (downF h) else 0)))
    fun _ => 0

/-- The product of the values of the pieces of a list. -/
noncomputable def listVal (D : List (WStendhalDiagram.Piece lam ν)) :
    TensorProductAlgebra Q lam ν :=
  (D.map (pieceVal Q lam)).prod

/-- The value of a list of pieces between two triples. -/
noncomputable def rawVal : (Raw lam ν →₀ k) →ₗ[k] TensorProductAlgebra Q lam ν :=
  Finsupp.linearCombination k fun x =>
    TensorProductAlgebra.idem Q lam x.2.2 * listVal Q lam x.2.1 *
      TensorProductAlgebra.idem Q lam x.1

variable {Q lam}

/-- The value of `rawVal` on one list. -/
theorem rawVal_single (a b : StendhalTriple lam ν) (D : List (WStendhalDiagram.Piece lam ν)) :
    rawVal Q lam (Finsupp.single (a, D, b) 1) = TensorProductAlgebra.idem Q lam b *
      listVal Q lam D * TensorProductAlgebra.idem Q lam a := by
  simp [rawVal]

/-- The idempotent of a triple is idempotent. -/
theorem idem_mul_self (s : StendhalTriple lam ν) : TensorProductAlgebra.idem Q lam s *
    TensorProductAlgebra.idem Q lam s = TensorProductAlgebra.idem Q lam s := by
  unfold TensorProductAlgebra.idem
  rw [← map_mul, StendhalAlgebra.idem_mul_idem]

/-- Idempotents of different triples are orthogonal. -/
theorem idem_mul_of_ne {s t : StendhalTriple lam ν} (h : s ≠ t) :
    TensorProductAlgebra.idem Q lam s * TensorProductAlgebra.idem Q lam t = 0 := by
  unfold TensorProductAlgebra.idem
  rw [← map_mul, StendhalAlgebra.idem_mul_idem_of_ne Q lam h, map_zero]

/-- The value of the word of straight strands is the idempotent. -/
theorem wordVal_idemF (s : StendhalTriple lam ν) : wordVal Q lam (idemF s) =
    TensorProductAlgebra.idem Q lam s := rfl

/-- The value of a generating diagram runs between its two triples. -/
theorem idem_mul_wordVal_ι (g : Gen lam ν) :
    TensorProductAlgebra.idem Q lam (genTop g) * wordVal Q lam (FreeAlgebra.ι k g) *
      TensorProductAlgebra.idem Q lam (genBottom g) =
      wordVal Q lam (FreeAlgebra.ι k g) := by
  rw [← wordVal_idemF, ← wordVal_idemF, ← map_mul, ← map_mul]
  refine congrArg (TensorProductAlgebra.mk Q lam) ?_
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · show StendhalAlgebra.mk Q lam (idemF s * idemF s * idemF s) =
      StendhalAlgebra.idem Q lam s
    rw [map_mul, map_mul]
    exact (congrArg (· * _) (StendhalAlgebra.idem_mul_idem Q lam s)).trans
      (StendhalAlgebra.idem_mul_idem Q lam s)
  · exact StendhalAlgebra.mk_rel Q lam (Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨a, s, rfl, rfl⟩)
  · exact StendhalAlgebra.mk_rel Q lam (Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨a, s, h, rfl, rfl⟩)
  · exact StendhalAlgebra.mk_rel Q lam (Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inl ⟨m, s, t, h, rfl, rfl⟩)
  · exact StendhalAlgebra.mk_rel Q lam (Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr ⟨m, s, t, h, rfl, rfl⟩)

/-- A piece of non-zero value is a local picture between its two triples, and its value runs
between them. -/
theorem pieceVal_eq (p : WStendhalDiagram.Piece lam ν) :
    pieceVal Q lam p = TensorProductAlgebra.idem Q lam p.top * pieceVal Q lam p *
      TensorProductAlgebra.idem Q lam p.bottom ∧
      (¬ p.IsValid → pieceVal Q lam p = 0) ∧ (p.redCount ≠ 0 → pieceVal Q lam p = 0) := by
  rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | x
  · exact ⟨(idem_mul_wordVal_ι (Q := Q) (Sum3.in₁ (a, s) : Gen lam ν)).symm,
      fun h => (h trivial).elim, fun h => (h rfl).elim⟩
  all_goals refine ⟨?_, fun h => ?_, fun h => ?_⟩
  all_goals simp only [pieceVal, Sum.elim_inl, Sum.elim_inr]
  · split_ifs with hs
    · exact (idem_mul_wordVal_ι (Q := Q) (Sum3.in₂ (Sum3.in₀ ⟨(a, s), hs⟩) : Gen lam ν)).symm
    · simp
  · exact dif_neg fun hs => h (StendhalTriple.neighbours_of_adjacent hs)
  · exact (h rfl).elim
  · split_ifs with hs
    · exact (idem_mul_wordVal_ι (Q := Q) (Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), hs⟩) : Gen lam ν)).symm
    · simp
  · exact dif_neg h
  · exact (h rfl).elim
  · split_ifs with hs
    · exact (idem_mul_wordVal_ι (Q := Q) (Sum3.in₂ (Sum3.in₂ ⟨(m, s, t), hs⟩) : Gen lam ν)).symm
    · simp
  · exact dif_neg h
  · exact (h rfl).elim
  · simp

/-- A list of non-zero value is a stack without red crossings. -/
theorem isStack_of_ne_zero {D : List (WStendhalDiagram.Piece lam ν)} {a b : StendhalTriple lam ν}
    (h : TensorProductAlgebra.idem Q lam b * listVal Q lam D *
      TensorProductAlgebra.idem Q lam a ≠ 0) :
    IsStack D a b ∧ ∀ p ∈ D, p.redCount = 0 := by
  induction D generalizing b with
  | nil =>
    refine ⟨?_, by simp⟩
    by_contra hab
    exact h (by simp [listVal, idem_mul_of_ne (Ne.symm hab)])
  | cons p D ih =>
    obtain ⟨hp, hv, hr⟩ := pieceVal_eq (Q := Q) p
    have e1 : TensorProductAlgebra.idem Q lam b * listVal Q lam (p :: D) *
        TensorProductAlgebra.idem Q lam a =
        (TensorProductAlgebra.idem Q lam b * TensorProductAlgebra.idem Q lam p.top) *
          pieceVal Q lam p * (TensorProductAlgebra.idem Q lam p.bottom * listVal Q lam D *
          TensorProductAlgebra.idem Q lam a) := by
      conv_lhs => rw [listVal, List.map_cons, List.prod_cons, hp]
      simp only [listVal, mul_assoc]
    have hb : p.top = b := by
      by_contra hb
      exact h (by rw [e1, idem_mul_of_ne (Ne.symm hb), zero_mul, zero_mul])
    have hpv : p.IsValid := by
      by_contra hc
      exact h (by rw [e1, hv hc, mul_zero, zero_mul])
    have hpr : p.redCount = 0 := by
      by_contra hc
      exact h (by rw [e1, hr hc, mul_zero, zero_mul])
    obtain ⟨h1, h2⟩ := ih (b := p.bottom) fun hc => h (by rw [e1, hc, mul_zero])
    exact ⟨⟨hpv, hb, h1⟩, List.forall_mem_cons.2 ⟨hpr, h2⟩⟩

/-- The value of a stack runs between its two triples. -/
theorem idem_mul_listVal_mul_idem {D : List (WStendhalDiagram.Piece lam ν)}
    {a b : StendhalTriple lam ν} (h : IsStack D a b) :
    TensorProductAlgebra.idem Q lam b * listVal Q lam D * TensorProductAlgebra.idem Q lam a =
      TensorProductAlgebra.idem Q lam b * listVal Q lam D := by
  induction D generalizing b with
  | nil =>
    obtain rfl : a = b := h
    simp [listVal, idem_mul_self]
  | cons p D ih =>
    obtain ⟨-, rfl, h⟩ := h
    rw [listVal, List.map_cons, List.prod_cons, (pieceVal_eq (Q := Q) p).1]
    have h' := ih h
    simp only [listVal, mul_assoc] at h' ⊢
    rw [h']

/-- A stack inside a longer one. -/
theorem isStack_middle {u D v : List (WStendhalDiagram.Piece lam ν)} {a b : StendhalTriple lam ν}
    (h : IsStack (u ++ D ++ v) a b) : ∃ a' b', IsStack D a' b' := by
  obtain ⟨c, h1, -⟩ := IsStack.split h
  obtain ⟨c', -, h2⟩ := IsStack.split h1
  exact ⟨c, c', h2⟩

/-- Two stacks of two pieces that differ by an exchange have the same value. -/
theorem listVal_exchange {p q : List (StendhalDiagram.Piece lam ν)}
    (he : StendhalDiagram.Exchange p q) {a b a' b' : StendhalTriple lam ν}
    (hp : IsStack (p.map Sum.inl) a b) (hq : IsStack (q.map Sum.inl) a' b') :
    listVal Q lam (p.map Sum.inl) = listVal Q lam (q.map Sum.inl) := by
  have key : ∀ {x y : FreeAlgebra k (Gen lam ν)}, IsotopyRel x y →
      wordVal Q lam x = wordVal Q lam y := fun h =>
    congrArg (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.mk_rel Q lam (Or.inr (Or.inl h)))
  have two : ∀ x y : WStendhalDiagram.Piece lam ν,
      listVal Q lam [x, y] = pieceVal Q lam x * pieceVal Q lam y := fun x y => by
    simp [listVal]
  rcases he with ⟨x, y, s, hxy, rfl, rfl⟩ | ⟨x, y, s, h1, h2, rfl, rfl⟩ |
    ⟨x, y, s, h1, h2, h3, rfl, rfl⟩ | ⟨x, m, s, t, hx, rfl, rfl⟩ | ⟨x, m, s, t, hx, rfl, rfl⟩ |
    ⟨x, m, s, t, rfl, rfl⟩ | ⟨x, m, s, t, rfl, rfl⟩ | ⟨m, m', s, t, t', u, hm, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, hm, rfl, rfl⟩ | ⟨m, m', s, t, t', u, hm, rfl, rfl⟩
  all_goals
    simp only [List.map_cons, List.map_nil] at hp hq ⊢
    obtain ⟨hp1, -, hp2, -, -⟩ := hp
    obtain ⟨hq1, -, hq2, -, -⟩ := hq
    rw [two, two]
  · exact (map_mul _ _ _).symm.trans ((key (Or.inl ⟨x, y, s, rfl, rfl⟩)).trans (map_mul _ _ _))
  · have hs := StendhalTriple.adjacent_of_neighbours hp1
    simp only [pieceVal, StendhalDiagram.cross, StendhalDiagram.dot, Sum.elim_inl, Sum.elim_inr,
      dif_pos hs, ← map_mul]
    exact key (Or.inr <| Or.inl ⟨x, y, s, hs, h1, h2, rfl, rfl⟩)
  · have hs := StendhalTriple.adjacent_of_neighbours hp1
    have hs' := StendhalTriple.adjacent_of_neighbours hp2
    have ha : s.Adjacent x := hs
    have hb : s.Adjacent y := hs'
    simp only [pieceVal, StendhalDiagram.cross, Sum.elim_inl, Sum.elim_inr]
    rw [dif_pos hs, dif_pos hb, dif_pos (show (s.swap x).Adjacent y from hb), dif_pos ha,
      ← map_mul, ← map_mul]
    exact key (Or.inr <| Or.inr <| Or.inl ⟨x, y, s, ha, hb, h1, h2, h3, rfl, rfl⟩)
  · have h : s.Step m t := hp1
    simp only [pieceVal, StendhalDiagram.left, StendhalDiagram.dot, Sum.elim_inl, Sum.elim_inr,
      dif_pos h, ← map_mul]
    exact key (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, m, s, t, h, rfl, rfl⟩)
  · have h : s.Step m t := hp1
    simp only [pieceVal, StendhalDiagram.right, StendhalDiagram.dot, Sum.elim_inl, Sum.elim_inr,
      dif_pos h, ← map_mul]
    exact key (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, m, s, t, h, rfl, rfl⟩)
  · have ht := StendhalTriple.adjacent_of_neighbours hp1
    have hs := StendhalTriple.adjacent_of_neighbours hq2
    have h : s.Step m t := hp2
    have h' : (s.swap x).Step m (t.swap x) := hq1
    simp only [pieceVal, StendhalDiagram.left, StendhalDiagram.cross, Sum.elim_inl, Sum.elim_inr,
      dif_pos ht, dif_pos hs, dif_pos h, dif_pos h', ← map_mul]
    exact key (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨x, m, s, t, h, h', hs, ht, rfl, rfl⟩)
  · have hs := StendhalTriple.adjacent_of_neighbours hp1
    have ht := StendhalTriple.adjacent_of_neighbours hq2
    have h : s.Step m t := hp2
    have h' : (s.swap x).Step m (t.swap x) := hq1
    simp only [pieceVal, StendhalDiagram.right, StendhalDiagram.cross, Sum.elim_inl, Sum.elim_inr,
      dif_pos hs, dif_pos ht, dif_pos h, dif_pos h', ← map_mul]
    exact key (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨x, m, s, t, h, h', hs, ht, rfl, rfl⟩)
  · have g1 : t.Step m' u := hp1
    have g2 : s.Step m t := hp2
    have g3 : t'.Step m u := hq1
    have g4 : s.Step m' t' := hq2
    simp only [pieceVal, StendhalDiagram.left, Sum.elim_inl, Sum.elim_inr,
      dif_pos g1, dif_pos g2, dif_pos g3, dif_pos g4, ← map_mul]
    exact key (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨m, m', s, t, t', u, g2, g1, g4, g3, hm, rfl, rfl⟩)
  · have g1 : s.Step m t := hp1
    have g2 : t.Step m' u := hp2
    have g3 : s.Step m' t' := hq1
    have g4 : t'.Step m u := hq2
    simp only [pieceVal, StendhalDiagram.right, Sum.elim_inl, Sum.elim_inr,
      dif_pos g1, dif_pos g2, dif_pos g3, dif_pos g4, ← map_mul]
    exact key (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨m, m', s, t, t', u, g1, g2, g3, g4, hm, rfl, rfl⟩)
  · have g1 : u.Step m' t := hp1
    have g2 : s.Step m t := hp2
    have g3 : t'.Step m u := hq1
    have g4 : t'.Step m' s := hq2
    simp only [pieceVal, StendhalDiagram.left, StendhalDiagram.right, Sum.elim_inl, Sum.elim_inr,
      dif_pos g1, dif_pos g2, dif_pos g3, dif_pos g4, ← map_mul]
    exact key (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr ⟨m, m', s, t, t', u, g2, g1, g4, g3, hm, rfl, rfl⟩)

/-- An exchange does not change the value of a list. -/
theorem slide_eq {D D' : List (WStendhalDiagram.Piece lam ν)} (h : Slide D D')
    {a b : StendhalTriple lam ν} (hD : IsStack D a b) (hD' : IsStack D' a b) :
    listVal Q lam D = listVal Q lam D' := by
  obtain ⟨u, v, p, q, he, rfl, rfl⟩ := h
  obtain ⟨_, _, hp⟩ := isStack_middle hD
  obtain ⟨_, _, hq⟩ := isStack_middle hD'
  have : listVal Q lam p = listVal Q lam q := by
    rcases he with ⟨p', q', he, rfl, rfl⟩ | ⟨m, x, s, rfl, rfl⟩ | ⟨m, x, s, rfl, rfl⟩ |
      ⟨m, m', s, t, -, -, rfl, rfl⟩ | ⟨m, m', s, t, -, -, rfl, rfl⟩ |
      ⟨m, m', s, -, -, -, rfl, rfl⟩
    · exact listVal_exchange he hp hq
    all_goals simp [listVal, pieceVal, redCross]
  simp only [listVal, List.map_append, List.prod_append] at this ⊢
  rw [this]

variable (Q lam)

/-- The value of the diagrams for the identity permutation. -/
noncomputable def spanVal : WStendhalModule k lam 1 ν →ₗ[k] TensorProductAlgebra Q lam ν :=
  Finsupp.linearCombination k fun x =>
    Quot.lift (fun D => TensorProductAlgebra.idem Q lam x.2.1 * listVal Q lam D.1 *
        TensorProductAlgebra.idem Q lam (x.1.relabel lam))
      (fun D D' h => by rw [slide_eq h D.2.1 D'.2.1]) x.2.2

variable {Q lam}

/-- A list without red crossings has red permutation `1`. -/
theorem redPerm_eq_one {D : List (WStendhalDiagram.Piece lam ν)}
    (h : ∀ p ∈ D, p.redCount = 0) : redPerm D = 1 := by
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  rcases p with p | p
  · rfl
  · exact absurd (h _ hp) Nat.one_ne_zero

/-- A list without red crossings is reduced for the identity. -/
theorem isReducedFor_one {D : List (WStendhalDiagram.Piece lam ν)}
    (h : ∀ p ∈ D, p.redCount = 0) : IsReducedFor 1 D := by
  refine ⟨by rw [redPerm_eq_one h, inv_one], (List.sum_eq_zero fun x hx => ?_).trans ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact h p hp
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ => ?_)).symm
    simp only [Equiv.Perm.one_apply]
    exact fun hc => lt_asymm hc.1 hc.2

/-- The value on the diagram of a list is the value of the list. -/
theorem spanVal_toSpan (y : Raw lam ν →₀ k) : spanVal Q lam (toSpan 1 y) = rawVal Q lam y := by
  refine LinearMap.congr_fun (raw_ext (f := spanVal Q lam ∘ₗ toSpan 1) (g := rawVal Q lam)
    fun ⟨a, D, b⟩ => ?_) y
  rw [LinearMap.comp_apply, rawVal_single]
  by_cases h : IsStack D a b ∧ IsReducedFor 1 D
  · rw [toSpan_of h.1 h.2]
    exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  · rw [toSpan_of_not h, map_zero]
    by_contra hne
    obtain ⟨h1, h2⟩ := isStack_of_ne_zero (Ne.symm hne)
    exact h ⟨h1, isReducedFor_one h2⟩

/-- A word stacked on lists multiplies their values on the left. -/
theorem rawVal_rawWord (p : FreeAlgebra k (Gen lam ν)) (y : Raw lam ν →₀ k) :
    rawVal Q lam (rawWord p y) = wordVal Q lam p * rawVal Q lam y := by
  classical
  induction p using FreeAlgebra.induction generalizing y with
  | grade0 r => simp [wordVal, Algebra.smul_def]
  | grade1 g =>
    refine LinearMap.congr_fun (raw_ext (f := rawVal Q lam ∘ₗ rawWord (FreeAlgebra.ι k g))
      (g := Algebra.lmul k (TensorProductAlgebra Q lam ν) (wordVal Q lam (FreeAlgebra.ι k g)) ∘ₗ
        rawVal Q lam)
      fun ⟨a, D, b⟩ => ?_) y
    simp only [LinearMap.comp_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', rawVal_single]
    simp only [rawWord, FreeAlgebra.lift_ι_apply, rawGen, Finsupp.linearCombination_single,
      one_smul]
    by_cases hb : b = (genBottom g).relabel lam
    · rw [if_pos hb, rawVal_single, hb]
      have hval : TensorProductAlgebra.idem Q lam (genTop g) *
          listVal Q lam ((genPieces lam g).map Sum.inl) *
          TensorProductAlgebra.idem Q lam (genBottom g) =
          wordVal Q lam (FreeAlgebra.ι k g) := by
        rcases g with s | ⟨x, s⟩ | ⟨⟨x, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
        · show TensorProductAlgebra.idem Q lam s * listVal Q lam [] *
              TensorProductAlgebra.idem Q lam s = TensorProductAlgebra.idem Q lam s
          simp [listVal, idem_mul_self]
        all_goals refine Eq.trans ?_ (idem_mul_wordVal_ι _)
        all_goals refine congrArg (fun z => _ * z * _) ?_
        all_goals simp only [listVal, genPieces, Sum.elim_inl, Sum.elim_inr, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        · rfl
        all_goals exact dif_pos h
      have hst := idem_mul_listVal_mul_idem (Q := Q) (isStack_genPieces lam g)
      rw [show (genBottom g).relabel lam = genBottom g from rfl,
        show (genTop g).relabel lam = genTop g from rfl] at *
      rw [← hval]
      simp only [← mul_assoc]
      simp only [mul_assoc _ (TensorProductAlgebra.idem Q lam (genBottom g)) (
          TensorProductAlgebra.idem Q lam (genBottom g)), idem_mul_self]
      rw [hst]
      simp only [listVal, List.map_append, List.prod_append, ← mul_assoc]
    · rw [if_neg hb, map_zero]
      have : wordVal Q lam (FreeAlgebra.ι k g) * TensorProductAlgebra.idem Q lam b = 0 := by
        rw [← idem_mul_wordVal_ι g, mul_assoc, idem_mul_of_ne fun h => hb h.symm, mul_zero]
      rw [← mul_assoc, ← mul_assoc, this, zero_mul, zero_mul]
  | mul a b ha hb => rw [map_mul, Module.End.mul_apply, ha, hb, map_mul, mul_assoc]
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, add_mul]

/-- Pieces put above lists multiply their values on the left. -/
theorem rawVal_prepend (u : List (WStendhalDiagram.Piece lam ν)) (t : StendhalTriple lam ν)
    (y : Raw lam ν →₀ k) :
    rawVal Q lam (prepend u t y) = TensorProductAlgebra.idem Q lam t * listVal Q lam u *
      rawVal Q lam y := by
  classical
  refine LinearMap.congr_fun (raw_ext (f := rawVal Q lam ∘ₗ prepend u t)
    (g := Algebra.lmul k (TensorProductAlgebra Q lam ν) (TensorProductAlgebra.idem Q lam t *
      listVal Q lam u) ∘ₗ rawVal Q lam) fun ⟨a, D, b⟩ => ?_) y
  simp only [LinearMap.comp_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', rawVal_single]
  simp only [prepend, Finsupp.linearCombination_single, one_smul]
  by_cases h : IsStack u b t
  · rw [if_pos h, rawVal_single, ← mul_assoc, ← mul_assoc, idem_mul_listVal_mul_idem h]
    simp only [listVal, List.map_append, List.prod_append, mul_assoc]
  · rw [if_neg h, map_zero, ← mul_assoc, ← mul_assoc]
    by_contra hne
    refine hne (Eq.symm ?_)
    have : TensorProductAlgebra.idem Q lam t * listVal Q lam u *
        TensorProductAlgebra.idem Q lam b = 0 := by
      by_contra hc
      exact h (isStack_of_ne_zero hc).1
    rw [this, zero_mul, zero_mul]

/-- The local relations hold for the values. -/
theorem localRelationSpan_le_ker :
    localRelationSpan Q lam 1 ν ≤ LinearMap.ker (spanVal Q lam (ν := ν)) := by
  refine Submodule.span_le.2 ?_
  rintro y (⟨u, t, x, p, q, h, rfl⟩ | ⟨u, D, p, q, s, t, h, rfl⟩)
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, spanVal_toSpan, rawVal_prepend]
    by_cases hu : ∀ p ∈ u, p.redCount = 0
    · have key : ∀ lam' : Fin l → I → ℕ, lam' = lam → ∀ p q : FreeAlgebra k (Gen lam' ν),
          StendhalAlgebra.Rel Q lam' ν p q →
          rawVal Q lam ((rawWord p - rawWord q : Module.End k (Raw lam ν →₀ k))
            (Finsupp.single x 1)) = 0 := by
        rintro lam' rfl p q h
        rw [LinearMap.sub_apply, map_sub, rawVal_rawWord p, rawVal_rawWord q]
        have : wordVal Q lam' p = wordVal Q lam' q :=
          congrArg (TensorProductAlgebra.mk Q lam') (StendhalAlgebra.mk_rel Q lam' h)
        rw [this, sub_self]
      rw [key _ (by rw [redPerm_eq_one hu]; rfl) p q h, mul_zero]
    · push Not at hu
      obtain ⟨z, hz, hz0⟩ := hu
      have : listVal Q lam u = 0 := by
        obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hz
        simp [listVal, (pieceVal_eq (Q := Q) z).2.2 hz0]
      rw [this, mul_zero, zero_mul]
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, spanVal_toSpan, map_sub, rawVal_single]
    have : listVal Q lam p = 0 ∧ listVal Q lam q = 0 := by
      rcases h with ⟨m, s, u, t, -, -, rfl, rfl⟩ | ⟨m, s, u, t, -, -, rfl, rfl⟩ |
        ⟨m, s, u, t, -, -, rfl, rfl⟩ | ⟨m, m', s, -, -, -, rfl, rfl⟩ <;>
      simp [listVal, pieceVal, redCross]
    obtain ⟨hp, hq⟩ := this
    simp only [listVal, List.map_append, List.prod_append] at hp hq ⊢
    simp [hp, hq]

/-- Violated diagrams have the value zero. -/
theorem violatedSubmodule_le_ker :
    violatedSubmodule k lam 1 ν ≤ LinearMap.ker (spanVal Q lam (ν := ν)) := by
  refine Submodule.span_le.2 ?_
  rintro y ⟨s, t, D, h, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, spanVal_toSpan, rawVal_single]
  rcases h with h | ⟨p, hp, hv⟩
  · rw [TensorProductAlgebra.idem_eq_zero_of_isViolated Q lam h, mul_zero]
  · obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hp
    have : pieceVal Q lam p = 0 := by
      rw [(pieceVal_eq (Q := Q) p).1, TensorProductAlgebra.idem_eq_zero_of_isViolated Q lam hv]
      simp
    simp [listVal, this]

variable (Q lam ν)

/-- The class in `B_1` of a combination of diagrams. -/
noncomputable def classOne (x : WStendhalModule k lam 1 ν) : BraidingBimodule Q lam 1 ν :=
  Submodule.Quotient.mk (p := LocalWQuotient.violatedSubbimodule Q lam 1 ν) (LocalWQuotient.mk x)

/-- The straight strands of all arrangements, in `B_1`. -/
noncomputable def braidingOneUnit : BraidingBimodule Q lam 1 ν :=
  classOne Q lam ν (toSpan 1 (rawOne k lam ν))

/-- The value of the classes in `B_1`. -/
noncomputable def braidingOneVal :
    BraidingBimodule Q lam 1 ν →+ TensorProductAlgebra Q lam ν :=
  QuotientAddGroup.lift (LocalWQuotient.violatedSubbimodule Q lam 1 ν).toAddSubgroup
    (QuotientAddGroup.lift (localRelationSpan Q lam 1 ν).toAddSubgroup
      (spanVal Q lam).toAddMonoidHom fun _ hx => localRelationSpan_le_ker hx)
    (by rintro _ ⟨x, hx, rfl⟩; exact violatedSubmodule_le_ker hx)

variable {Q lam ν}

/-- The value of the class of a combination of lists. -/
theorem braidingOneVal_classOne (x : WStendhalModule k lam 1 ν) :
    braidingOneVal Q lam ν (classOne Q lam ν x) = spanVal Q lam x := rfl

/-- Every element of `B_1` is the class of a combination of diagrams. -/
theorem classOne_surjective : Function.Surjective (classOne Q lam ν) := fun y => by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x, rfl⟩

/-- The class of a word acting at the top. -/
theorem wordVal_smul_classOne (p : FreeAlgebra k (Gen lam ν)) (x : WStendhalModule k lam 1 ν) :
    wordVal Q lam p • classOne Q lam ν x =
      classOne Q lam ν (FreeAlgebra.lift k (WStendhalModule.topValue k lam 1 ν).gen p x) := by
  show BraidingBimodule.topHom Q lam 1 ν (RingQuot.mkAlgHom k _ (StendhalAlgebra.mk Q lam p)) _ = _
  rw [← AlgHom.coe_toRingHom, RingQuot.mkAlgHom_coe]
  unfold BraidingBimodule.topHom
  erw [RingQuot.lift_mkRingHom_apply]
  refine congrArg (Submodule.Quotient.mk (p := LocalWQuotient.violatedSubbimodule Q lam 1 ν)) ?_
  show LocalWQuotient.action Q lam 1 ν (StendhalAlgebra.mk Q lam p ⊗ₜ 1) (LocalWQuotient.mk x) = _
  unfold LocalWQuotient.action
  erw [Algebra.TensorProduct.lift_tmul]
  rw [map_one, mul_one]
  exact LocalWQuotient.topAction_mk p x

/-- The value commutes with the action at the top. -/
theorem braidingOneVal_smul (a : TensorProductAlgebra Q lam ν)
    (y : BraidingBimodule Q lam 1 ν) :
    braidingOneVal Q lam ν (a • y) = a * braidingOneVal Q lam ν y := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k _ a
  obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective k _ a
  obtain ⟨x, rfl⟩ := classOne_surjective y
  show braidingOneVal Q lam ν (wordVal Q lam p • _) = wordVal Q lam p * _
  rw [wordVal_smul_classOne, braidingOneVal_classOne, braidingOneVal_classOne]
  induction x using WStendhalModule.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, mul_add]
  | smul z c =>
    obtain ⟨s, t, D⟩ := z
    induction D using Quot.ind with
    | mk D =>
      have : (WStendhalModule.of ⟨s, t, Quot.mk _ D⟩ : WStendhalModule k lam 1 ν) =
          toSpan 1 (Finsupp.single (s.relabel lam, D.1, t) 1) := by
        rw [toSpan_of D.2.1 D.2.2]; rfl
      rw [map_smul, map_smul, map_smul, this, top_toSpan, spanVal_toSpan, spanVal_toSpan,
        rawVal_rawWord, mul_smul_comm]

/-- The straight strands have the value `1`. -/
theorem braidingOneVal_unit : braidingOneVal Q lam ν (braidingOneUnit Q lam ν) = 1 := by
  rw [braidingOneUnit, braidingOneVal_classOne, spanVal_toSpan, rawOne, map_sum]
  simp only [rawVal_single]
  simp only [listVal, List.map_nil, List.prod_nil, mul_one, idem_mul_self]
  rw [← map_one (TensorProductAlgebra.mk Q lam), ← StendhalAlgebra.sum_idem Q lam, map_sum]
  rfl

/-- The word in generating diagrams of a stack without red crossings stacked on the straight
strands is the stack. -/
theorem exists_word {D : List (WStendhalDiagram.Piece lam ν)} {a b : StendhalTriple lam ν}
    (hD : IsStack D a b) (h0 : ∀ p ∈ D, p.redCount = 0) :
    ∃ p : FreeAlgebra k (Gen lam ν),
      rawWord p (rawOne k lam ν) = Finsupp.single (a, D, b) 1 := by
  classical
  induction D generalizing b with
  | nil =>
    obtain rfl : a = b := hD
    refine ⟨idemF a, ?_⟩
    rw [idemF, rawWord, FreeAlgebra.lift_ι_apply, rawOne, map_sum, Finset.sum_eq_single a]
    · simp [rawGen, genPieces, genBottom, genTop, Finsupp.linearCombination_single]
    · intro c _ hc
      simp [rawGen, genBottom, Finsupp.linearCombination_single, hc]
    · simp
  | cons p D ih =>
    obtain ⟨hp, htop, hD⟩ := hD
    obtain ⟨w, hw⟩ := ih hD fun q hq => h0 q (List.mem_cons_of_mem _ hq)
    obtain ⟨g, hg, hgb, hgt⟩ : ∃ g : Gen lam ν, (genPieces lam g).map Sum.inl = [p] ∧
        (genBottom g).relabel lam = p.bottom ∧ (genTop g).relabel lam = p.top := by
      rcases p with (⟨x, s⟩ | ⟨x, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | x
      · exact ⟨Sum3.in₁ (x, s), rfl, rfl, rfl⟩
      · exact ⟨Sum3.in₂ (Sum3.in₀ ⟨(x, s), StendhalTriple.adjacent_of_neighbours hp⟩),
          rfl, rfl, rfl⟩
      · exact ⟨Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), hp⟩), rfl, rfl, rfl⟩
      · exact ⟨Sum3.in₂ (Sum3.in₂ ⟨(m, s, t), hp⟩), rfl, rfl, rfl⟩
      · exact absurd (h0 _ (List.mem_cons_self ..)) Nat.one_ne_zero
    refine ⟨FreeAlgebra.ι k g * w, ?_⟩
    rw [map_mul, Module.End.mul_apply, hw, rawWord, FreeAlgebra.lift_ι_apply]
    simp [rawGen, Finsupp.linearCombination_single, hgb, hgt, hg, htop]

/-- `T^λ` times the straight strands is all of `B_1`. -/
theorem smul_braidingOneUnit_surjective :
    Function.Surjective fun a : TensorProductAlgebra Q lam ν => a • braidingOneUnit Q lam ν := by
  intro y
  obtain ⟨x, rfl⟩ := classOne_surjective y
  show ∃ a : TensorProductAlgebra Q lam ν, a • braidingOneUnit Q lam ν = _
  suffices h : ∃ p, FreeAlgebra.lift k (WStendhalModule.topValue k lam 1 ν).gen p
      (toSpan 1 (rawOne k lam ν)) = x by
    obtain ⟨p, hp⟩ := h
    exact ⟨wordVal Q lam p, by rw [braidingOneUnit, wordVal_smul_classOne, hp]⟩
  induction x using WStendhalModule.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' + b', by rw [map_add, LinearMap.add_apply, ha, hb]⟩
  | smul z c =>
    obtain ⟨s, t, D⟩ := z
    induction D using Quot.ind with
    | mk D =>
      obtain ⟨D, hD, hred⟩ := D
      have h0 : ∀ p ∈ D, p.redCount = 0 := by
        intro p hp
        have h1 : (D.map WStendhalDiagram.Piece.redCount).sum = 0 := hred.2.trans
          (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ hc =>
            lt_asymm hc.1 hc.2))
        exact List.sum_eq_zero_iff.1 h1 _ (List.mem_map_of_mem hp)
      obtain ⟨w, hw⟩ := exists_word (k := k) hD h0
      refine ⟨c • w, ?_⟩
      rw [map_smul, LinearMap.smul_apply, top_toSpan, hw, toSpan_of hD hred]
      rfl

/-- `B_1` is `T^λ`: the straight strands are a free generator for the action at the top. -/
noncomputable def braidingOneEquiv :
    TensorProductAlgebra Q lam ν ≃ₗ[TensorProductAlgebra Q lam ν] BraidingBimodule Q lam 1 ν :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (braidingOneUnit Q lam ν))
    ⟨Function.LeftInverse.injective (g := braidingOneVal Q lam ν) fun a => by
        simp [braidingOneVal_smul, braidingOneVal_unit],
      smul_braidingOneUnit_surjective⟩

/-- The value takes the element back. -/
theorem braidingOneEquiv_symm_apply (y : BraidingBimodule Q lam 1 ν) :
    (braidingOneEquiv (Q := Q) (lam := lam) (ν := ν)).symm y = braidingOneVal Q lam ν y := by
  obtain ⟨a, rfl⟩ := (braidingOneEquiv (Q := Q) (lam := lam) (ν := ν)).surjective y
  rw [LinearEquiv.symm_apply_apply]
  show a = braidingOneVal Q lam ν (a • braidingOneUnit Q lam ν)
  rw [braidingOneVal_smul, braidingOneVal_unit, mul_one]

/-- The algebra acts alike on the straight strands from both sides. -/
theorem op_smul_braidingOneUnit (a : TensorProductAlgebra Q lam ν) :
    (MulOpposite.op a : (TensorProductAlgebra Q (lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹) ν)ᵐᵒᵖ) •
        braidingOneUnit Q lam ν = a • braidingOneUnit Q lam ν := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k _ a
  obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective k _ a
  show MulOpposite.op (TensorProductAlgebra.mk Q (lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹)
      (StendhalAlgebra.mk Q (lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹) p)) • braidingOneUnit Q lam ν =
    wordVal Q lam p • braidingOneUnit Q lam ν
  rw [braidingOneUnit, wordVal_smul_classOne, BraidingBimodule.op_mk_smul_eq, top_toSpan]
  refine congrArg (Submodule.Quotient.mk (p := LocalWQuotient.violatedSubbimodule Q lam 1 ν)) ?_
  show LocalWQuotient.topAction Q lam 1 ν 1
    ((LocalWQuotient.bottomAction Q lam 1 ν _).unop (LocalWQuotient.mk _)) = _
  rw [map_one]
  refine (LocalWQuotient.bottomAction_mk _ _).trans (congrArg LocalWQuotient.mk ?_)
  refine (bottom_toSpan (lam' := lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹) p (rawOne k lam ν)).trans ?_
  exact congrArg (toSpan 1) (rawWordBottom_rawOne (lam' := lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹) p)

end FoamCat.Webster
