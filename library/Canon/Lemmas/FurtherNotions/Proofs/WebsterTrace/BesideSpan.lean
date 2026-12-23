import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxValues
import Canon.FoamCategories.Webster.Proofs.CupFirst.FrontSpan
import Canon.FoamCategories.Webster.Proofs.RedKLR.RotatedTail

/-!
# The diagrams of the box of a cup beside the other strands

For a cup at the first place every diagram below is one of the box beside the other strands, up to
those that go through an arrangement without the box in front. The latter go to zero in the
bimodule of the cup.

## Main definitions

* `FurtherNotions.WebsterTrace.IsFront`: an arrangement with the box in front.
* `FurtherNotions.WebsterTrace.besideSpan`, `FurtherNotions.WebsterTrace.behindSpan`: the two spans.

## Main results

* `FurtherNotions.WebsterTrace.mem_besideSpan_sup`: every diagram is in their sum.
* `FurtherNotions.WebsterTrace.frontClass_mul_e_eq_zero`: what goes to zero.
-/

noncomputable section

universe u v

namespace FurtherNotions.WebsterTrace

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.KLR (leftPart rightPart)
open Canon.Stendhal (RedAlgebra redUnit redCount Triple extParams colours toSeq_mul_redUnit
  redUnit_mul_toSeq)
open FloerLinks.Webster hiding leftPart
open FloerLinks.Webster.Stendhal
open FloerLinks.Webster.RedKLR FloerLinks.Webster.CupFirst
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

/-- A selection whose last colour comes before all that is left out is an initial part. -/
theorem eq_append_of_parts {I : Type*} {c : ℕ} : ∀ {f : List Bool} {L A B : List (I ⊕ ℕ)},
    f.length = L.length → leftPart f L = A ++ [Sum.inr c] → rightPart f L = B →
    (L.filterMap Sum.getRight?).Pairwise (· < ·) →
    (∀ b B', B = b :: B' → ∃ m, b = Sum.inr m ∧ c < m) → L = A ++ Sum.inr c :: B
  | [], [], A, B, _, h, _, _, _ => by simp [leftPart] at h
  | [], _ :: _, _, _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _, _ => by simp at hl
  | true :: f, x :: L, [], B, hl, h, hr, hp, hB => by
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    obtain rfl := eq_replicate_false_of_leftPart_eq_nil (by simpa using hl) h'
    have hrep : ∀ L : List (I ⊕ ℕ), rightPart (List.replicate L.length false) L = L := fun L => by
      induction L with
      | nil => rfl
      | cons x L ih => exact congrArg (x :: ·) ih
    rw [← hr]
    exact congrArg (Sum.inr c :: ·) (hrep L).symm
  | true :: f, x :: L, a :: A, B, hl, h, hr, hp, hB => by
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    have hp' : (L.filterMap Sum.getRight?).Pairwise (· < ·) :=
      hp.sublist ((List.sublist_cons_self x L).filterMap _)
    rw [eq_append_of_parts (by simpa using hl) h' hr hp' hB]
    rfl
  | false :: f, x :: L, A, B, hl, h, hr, hp, hB => by
    obtain ⟨m, rfl, hm⟩ := hB x _ hr.symm
    have hc : Sum.inr c ∈ L := (leftPart_sublist f L).subset
      ((show leftPart f L = _ from h) ▸ by simp)
    have hp' : ∀ a, Sum.inr a ∈ L → m < a := by
      have h2 : (∀ a, Sum.inr a ∈ L → m < a) ∧
        (L.filterMap Sum.getRight?).Pairwise (· < ·) := by simpa using hp
      exact h2.1
    exact absurd (hp' c hc) hm.asymm

section Shape

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {l : ℕ} {Lam : Fin (l + 2) → I → ℕ} {μ g : I →₀ ℕ}
  {R : Submodule k (Canon.StendhalAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g)}
  (hmul : ∀ r ∈ R, ∀ u, r * u ∈ R)
  (hedge : HasBlackEdges (R : Set (Canon.StendhalAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g)))
  {s : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
    embedContent (restColour (0 : Fin (l + 1))) μ l)} {S : Triple (μ + g) (l + 2)}

/-- An arrangement with the box in front and a red strand behind it. -/
def IsFront (S : Triple (μ + g) (l + 2)) : Prop :=
  ∃ (w : Triple μ l) (z : Triple g 2), ¬ w.IsViolated ∧
    ¬ (IsBlackAt 0 z ∨ IsBlackAt (Canon.KLR.size g + 2 - 1) z) ∧ S = insertBox w 0 z

include hmul hedge in
/-- **Only at these arrangements something is left.** -/
theorem isFront_of_not_dead (hs : s.1 = S.toSeq.1) (f : Canon.KLR.Shuffle _ _ s)
    (hf : ¬ IsDeadShuffle
      ((boxKilledColours P Lam 0 g R).map (embedIso P g (redValue_boxColour 0 Lam)).toLinearMap)
      ((restKilled P Lam 0 μ).map (embedIso P μ (redValue_restColour 0 Lam)).toLinearMap) f) :
    IsFront S := by
  obtain ⟨⟨z, hz⟩, w, hw⟩ := keepsOrders_of_toSeq (S := S) hs f
  have hord : (s.1.filterMap Sum.getRight?).Pairwise (· < ·) :=
    pairwise_getRight_of_sublist S (hs ▸ List.Sublist.refl _)
  have hzed : ¬ (IsBlackAt 0 z ∨ IsBlackAt (Canon.KLR.size g + 2 - 1) z) := fun h => hf <|
    Or.inl fun a => by
      obtain ⟨x, rfl⟩ := (embedIso P g (redValue_boxColour 0 Lam)).surjective a
      rw [← hz, embedSeq, ← embedIso_e P g (redValue_boxColour 0 Lam), ← map_mul]
      exact Submodule.mem_map_of_mem (mul_e_mem_boxKilledColours hmul hedge h x)
  have hwv : ¬ w.IsViolated := fun ⟨i, L, hL⟩ => hf <| Or.inr fun b => by
    obtain ⟨y, rfl⟩ := (embedIso P μ (redValue_restColour 0 Lam)).surjective b
    rw [← hw, embedSeq, ← embedIso_e P μ (redValue_restColour 0 Lam), ← map_mul]
    exact Submodule.mem_map_of_mem (Submodule.mem_sup_left (e_mem_blackFirst (i := i)
      (L := colours 0 L) (congrArg (colours 0) hL) y))
  refine ⟨w, z, hwv, hzed, Canon.Stendhal.Triple.toSeq_injective (Canon.KLR.Seq.ext ?_)⟩
  obtain ⟨M, -, hleft⟩ := exists_leftSeq_eq_of_not_dead hmul hedge hord f hf
  rw [toSeq_insertBox (j := (0 : Fin (l + 1))) rfl, hz, hw, ← hs]
  rw [hleft]
  have := eq_append_of_parts (f := f.1) (L := s.1) (by rw [s.length_eq]; exact f.2.1) hleft rfl
    hord (fun b B' hb => ?_)
  · rw [List.append_assoc, List.singleton_append]
    exact this
  · have hb' : (colours 0 w.1).map (strandColour I (restColour (0 : Fin (l + 1)))) = b :: B' :=
      (congrArg Canon.KLR.Seq.val hw).trans hb
    rcases hw1 : w.1 with _ | ⟨_ | i, L⟩
    · simp [hw1, colours] at hb'
    · rw [hw1, colours, List.map_cons, strandColour_inr] at hb'
      exact ⟨_, (List.cons.inj hb').1.symm, by show 0 + 1 < 2; omega⟩
    · exact absurd ⟨i, L, hw1⟩ hwv

end Shape

section Vanishing

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  [Fact (IsParameterPolynomials C Q)] (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q)

omit [Fintype I] in
/-- **Nothing is left below the other arrangements.** -/
theorem frontClass_mul_e_eq_zero (hmod : HasCapModules C Q D w lamPlus 0 ν)
    {S : Triple (μ + g) (l + 2)} (hS : ¬ IsFront S)
    (y : Canon.StendhalAlgebra hQ.toOther lamPlus (μ + g)) :
    frontClass C Q D w lamPlus ν (toBelow C Q w lamPlus 0 hν hg hQ
      (y * Canon.StendhalAlgebra.e hQ.toOther lamPlus S)) = 0 := by
  obtain ⟨r, rfl⟩ := cornerValue_surjective y
  let s : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
      embedContent (restColour (0 : Fin (l + 1))) μ l) :=
    ⟨S.toSeq.1, by rw [embedContent_add]; exact S.toSeq.2⟩
  set φ := Canon.KLR.weightCast (extParams hQ.toOther lamPlus)
    (embedContent_add (0 : Fin (l + 1)) μ g)
  have hes : φ (Canon.KLR.e (extParams hQ.toOther lamPlus) s) = Canon.KLR.e _ S.toSeq :=
    Canon.KLR.weightCast_e _ _ _
  have hdead := fun f : Canon.KLR.Shuffle _ _ s => not_not.1 fun h =>
    hS (isFront_of_not_dead (R := boxSubmodule C Q D w lamPlus hg hQ)
      (fun r hr b => mul_mem_boxSubmodule hg hQ hr b) (hasBlackEdges_boxRelations hg hQ) rfl f h)
  set u := redUnit hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g with hu
  set u' := redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ with hu'
  have huu' : u' * u' = u' := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have h := (frontClass_eq_zero_iff (S := S) (s := s) hν hg hQ hmod rfl
    (φ.symm (boxJoin 0 lamPlus hQ.toOther μ g (u ⊗ₜ u') * r))).2 (by
      have := mem_juxtaposeKilled_of_no_shuffle hdead (restTop lamPlus μ g hQ *
        φ.symm (boxJoin 0 lamPlus hQ.toOther μ g (u ⊗ₜ u') * r))
      rwa [← mul_assoc, Canon.KLR.concatUnit_mul_juxtapose] at this)
  have htop : φ (restTop lamPlus μ g hQ) = boxJoin 0 lamPlus hQ.toOther μ g (1 ⊗ₜ u') := by
    rw [boxJoin_tmul, map_one]
  rw [map_mul φ, map_mul φ, hes, AlgEquiv.apply_symm_apply, htop, ← mul_assoc, ← boxJoin_mul_tmul,
    one_mul, huu', mul_assoc, frontClass_boxJoin_redUnit_mul, belowValue_mul_e] at h
  exact (congrArg _ (map_mul _ _ _)).trans h

end Vanishing

section Parts

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  [Fact (IsParameterPolynomials C Q)] (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q)

omit [Fintype I] in
/-- A diagram of the box beside one of the others splits. -/
theorem belowValue_boxJoin (x : RedAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g)
    (b : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ) :
    belowValue C Q w lamPlus hν hg hQ (boxJoin 0 lamPlus hQ.toOther μ g
        ((redUnit hQ.toOther _ g * x * redUnit hQ.toOther _ g) ⊗ₜ
          (redUnit hQ.toOther _ μ * b * redUnit hQ.toOther _ μ))) =
      boxBelow C Q w lamPlus ν (boxBlockClass C Q w lamPlus hg hQ x) *
        restBelow C Q w lamPlus hν hg hQ b := by
  set u := redUnit hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g with hu
  set u' := redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ with hu'
  have huu : u * u = u := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have huu' : u' * u' = u' := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have hU : boxJoin 0 lamPlus hQ.toOther μ g ((u * x * u) ⊗ₜ u') * redUnit hQ.toOther lamPlus _ =
      boxJoin 0 lamPlus hQ.toOther μ g ((u * x * u) ⊗ₜ u') := by
    rw [show (u * x * u) ⊗ₜ[k] u' = (u * x * u * u) ⊗ₜ[k] (u' * u') by
      rw [mul_assoc (u * x), huu, huu'], boxJoin_mul_tmul, mul_assoc,
      (redUnit_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl).2]
  rw [boxBelow_boxBlockClass hν hg hQ, restBelow_eq, ← hu, ← hu']
  show toBelow C Q w lamPlus 0 hν hg hQ _ =
    toBelow C Q w lamPlus 0 hν hg hQ _ * toBelow C Q w lamPlus 0 hν hg hQ _
  refine Eq.trans (congrArg _ ?_) (map_mul _ _ _)
  rw [← cornerValue_mul, hU, ← boxJoin_mul_tmul, mul_assoc (u * x) u u, huu, ← mul_assoc,
    ← mul_assoc, huu']

end Parts

section BoxList

variable {I : Type u} {g : I →₀ ℕ}

/-- An arrangement of the box without a black strand at an edge. -/
theorem exists_list_of_not_black {z : Triple g 2}
    (hz : ¬ (IsBlackAt 0 z ∨ IsBlackAt (Canon.KLR.size g + 2 - 1) z)) :
    ∃ M : List I, M.length = Canon.KLR.size g ∧ z.1 = none :: (M.map some ++ [none]) := by
  have hzero : ∀ L : List (Option I), redCount L = 0 → ∃ M : List I, L = M.map some := fun L => by
    induction L with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons o L ih =>
      intro h
      rcases o with _ | i
      · simp [redCount] at h
      · obtain ⟨M, rfl⟩ := ih h
        exact ⟨i :: M, rfl⟩
  have hlen : z.1.length = Canon.KLR.size g + 2 := z.length_eq
  obtain ⟨L, hL⟩ : ∃ L, z.1 = none :: (L ++ [none]) := by
    rcases hz1 : z.1 with _ | ⟨o, L⟩
    · simp [hz1] at hlen
    obtain rfl | ⟨L, o', rfl⟩ := L.eq_nil_or_concat'
    · simp [hz1] at hlen
    obtain rfl : o = none := Option.eq_none_iff_forall_ne_some.2 fun i h => hz (Or.inl ⟨i, by
      rw [hz1, h]; rfl⟩)
    obtain rfl : o' = none := Option.eq_none_iff_forall_ne_some.2 fun i h => hz (Or.inr ⟨i, by
      rw [hz1] at hlen ⊢
      simp only [List.length_cons, List.length_append, List.length_nil] at hlen
      rw [h, show Canon.KLR.size g + 2 - 1 = L.length + 1 by omega]
      simp⟩)
    exact ⟨L, rfl⟩
  obtain ⟨M, rfl⟩ := hzero L (by
    have h : redCount z.1 = 2 := z.redCount_eq
    have happ : ∀ A B : List (Option I), redCount (A ++ B) = redCount A + redCount B :=
      fun A B => by
        induction A with
        | nil => simp [redCount]
        | cons o A ih =>
          rcases o with _ | i
          · simp [redCount, ih]
            omega
          · simp [redCount, ih]
    rw [hL] at h
    simp only [redCount, happ] at h
    omega)
  refine ⟨M, ?_, hL⟩
  rw [hL] at hlen
  simp only [List.length_cons, List.length_append, List.length_map, List.length_nil] at hlen
  omega

end BoxList

section Span

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {l : ℕ} {Lam : Fin (l + 2) → I → ℕ} {μ g : I →₀ ℕ}

variable (P Lam μ g) in
/-- What factors through an arrangement without the box in front. -/
def behindSpan : Submodule k (Canon.StendhalAlgebra P Lam (μ + g)) :=
  Submodule.span k {a | ∃ y S y', ¬ IsFront S ∧ a = y * Canon.StendhalAlgebra.e P Lam S * y'}

variable (P Lam μ g) in
/-- The diagrams of the box beside those of the other strands. -/
def besideSpan : Submodule k (Canon.StendhalAlgebra P Lam (μ + g)) :=
  Submodule.span k {a | ∃ x b, a = cornerValue P Lam (μ + g) (boxJoin 0 Lam P μ g
    ((redUnit P _ g * x * redUnit P _ g) ⊗ₜ (redUnit P _ μ * b * redUnit P _ μ)))}

/-- Products stay beside. -/
theorem mul_mem_besideSpan {a a' : Canon.StendhalAlgebra P Lam (μ + g)}
    (ha : a ∈ besideSpan P Lam μ g) (ha' : a' ∈ besideSpan P Lam μ g) :
    a * a' ∈ besideSpan P Lam μ g := by
  have huu : redUnit P (boxLabels Lam (0 : Fin (l + 1))) g * redUnit P _ g = redUnit P _ g :=
    (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have huu' : redUnit P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ * redUnit P _ μ = redUnit P _ μ :=
    (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  induction ha using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | mem a ha =>
    obtain ⟨x, b, rfl⟩ := ha
    induction ha' using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | mem a' ha' =>
      obtain ⟨x', b', rfl⟩ := ha'
      refine Submodule.subset_span ⟨x * redUnit P _ g * x', b * redUnit P _ μ * b', ?_⟩
      have hU : boxJoin 0 Lam P μ g ((redUnit P _ g * x * redUnit P _ g) ⊗ₜ
            (redUnit P _ μ * b * redUnit P _ μ)) * redUnit P Lam (μ + g) =
          boxJoin 0 Lam P μ g ((redUnit P _ g * x * redUnit P _ g) ⊗ₜ
            (redUnit P _ μ * b * redUnit P _ μ)) := by
        conv_lhs => rw [← huu, ← huu', ← mul_assoc, ← mul_assoc, boxJoin_mul_tmul, mul_assoc,
          (redUnit_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl).2, ← boxJoin_mul_tmul]
        rw [mul_assoc _ (redUnit P _ g) (redUnit P _ g), huu,
          mul_assoc _ (redUnit P _ μ) (redUnit P _ μ), huu']
      rw [← cornerValue_mul, hU, ← boxJoin_mul_tmul]
      congr 3
      · simp only [← mul_assoc]
        rw [mul_assoc (_ * x) (redUnit P _ g) (redUnit P _ g), huu]
      · simp only [← mul_assoc]
        rw [mul_assoc (_ * b) (redUnit P _ μ) (redUnit P _ μ), huu']

end Span

section Span

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {l : ℕ} {Lam : Fin (l + 2) → I → ℕ} {μ g : I →₀ ℕ}

/-- The box in front of one arrangement of the other strands is beside. -/
theorem hom_mem_besideSpan (w : Triple μ l)
    (a : Canon.StendhalAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g) :
    (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl w)).hom P a ∈ besideSpan P Lam μ g := by
  obtain ⟨x, rfl⟩ := cornerValue_surjective a
  refine Submodule.subset_span ⟨x, Canon.KLR.e _ w.toSeq, ?_⟩
  rw [redUnit_mul_toSeq, toSeq_mul_redUnit, cornerValue_boxJoin (j := (0 : Fin (l + 1))) rfl]

/-- What is not behind goes through arrangements with the box in front. -/
theorem mul_mem_behindSpan {a : Canon.StendhalAlgebra P Lam (μ + g)}
    (ha : a ∈ behindSpan P Lam μ g) (y y' : Canon.StendhalAlgebra P Lam (μ + g)) :
    y * a * y' ∈ behindSpan P Lam μ g := by
  induction ha using Submodule.span_induction with
  | zero => rw [mul_zero, zero_mul]; exact zero_mem _
  | add _ _ _ _ h h' => rw [mul_add, add_mul]; exact add_mem h h'
  | smul c _ _ h => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | mem a ha =>
    obtain ⟨z, S, z', hS, rfl⟩ := ha
    exact Submodule.subset_span ⟨y * z, S, z' * y', hS, by simp only [mul_assoc]⟩

/-- A black strand at an edge of the box does not leave the box in front. -/
theorem not_isFront_insertBox (w : Triple μ l) {z : Triple g 2}
    (hz : IsBlackAt 0 z ∨ IsBlackAt (Canon.KLR.size g + 2 - 1) z) :
    ¬ IsFront (insertBox w 0 z) := by
  rintro ⟨w', z', -, hz', h⟩
  have h1 := congrArg (fun S : Triple (μ + g) (l + 2) => S.1) h
  simp only [insertBox_val, List.take_zero, List.nil_append, List.drop_zero] at h1
  have : z = z' := Canon.Stendhal.Triple.ext
    (List.append_inj_left h1 (by rw [z.length_eq, z'.length_eq]))
  exact hz' (this ▸ hz)

/-- **Every diagram is one of the box beside the other strands, up to those that go through
another arrangement.** -/
theorem mem_besideSpan_sup (y : Canon.StendhalAlgebra P Lam (μ + g)) :
    y ∈ besideSpan P Lam μ g ⊔ behindSpan P Lam μ g := by
  -- what goes through a black strand at an edge of the box
  let R : Submodule k (Canon.StendhalAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g) :=
    Submodule.span k {a | ∃ r z r', (IsBlackAt 0 z ∨ IsBlackAt (Canon.KLR.size g + 2 - 1) z) ∧
      a = r * Canon.StendhalAlgebra.e P _ z * r'}
  have hmul : ∀ r ∈ R, ∀ u, r * u ∈ R := fun r hr u => by
    induction hr using Submodule.span_induction with
    | zero => rw [zero_mul]; exact zero_mem _
    | add _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
    | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
    | mem a ha =>
      obtain ⟨r, z, r', hz, rfl⟩ := ha
      exact Submodule.subset_span ⟨r, z, r' * u, hz, by simp only [mul_assoc]⟩
  have hedge : HasBlackEdges
      (R : Set (Canon.StendhalAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g)) :=
    fun r z hz => Submodule.subset_span ⟨r, z, 1, hz, (mul_one _).symm⟩
  have hsum : y = ∑ S : Triple (μ + g) (l + 2), ∑ S' : Triple (μ + g) (l + 2),
      Canon.StendhalAlgebra.e P Lam S * y * Canon.StendhalAlgebra.e P Lam S' := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, Canon.StendhalAlgebra.sum_e, one_mul, mul_one]
  rw [hsum]
  refine sum_mem fun S _ => sum_mem fun S' _ => ?_
  by_cases hS : IsFront S
  swap
  · exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨1, S, y * Canon.StendhalAlgebra.e P Lam S', hS, by rw [one_mul, mul_assoc]⟩)
  by_cases hS' : IsFront S'
  swap
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨_, S', 1, hS', (mul_one _).symm⟩)
  obtain ⟨w, z, -, -, rfl⟩ := hS
  obtain ⟨w', z', -, hz', rfl⟩ := hS'
  obtain ⟨M, hM, hz1⟩ := exists_list_of_not_black hz'
  have hmem := unit_mul_e_mem (P := P) hmul hedge w (insertBox w' 0 z') (pre := []) (mid := M)
    (post := w'.1) (by simp [hz1]) (by simpa using hM) y
  have he : ∀ (w : Triple μ l) (z : Triple g 2), Canon.StendhalAlgebra.e P Lam (insertBox w 0 z) =
      (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl w)).hom P
        (Canon.StendhalAlgebra.e P _ z) :=
    fun w z => by rw [Canon.Stendhal.Placement.hom_e, idem_frame]
  have heu : Canon.StendhalAlgebra.e P Lam (insertBox w 0 z) *
      (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl w)).unit P =
      Canon.StendhalAlgebra.e P Lam (insertBox w 0 z) := by
    rw [he, ← Canon.Stendhal.Placement.hom_one, ← map_mul, mul_one]
  have hstep : ∀ x ∈ frontSpan R w (insertBox w' 0 z'),
      Canon.StendhalAlgebra.e P Lam (insertBox w 0 z) * x ∈
        besideSpan P Lam μ g ⊔ behindSpan P Lam μ g := fun x hx => by
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 hx
    rw [mul_add]
    clear hx
    refine add_mem ?_ ?_
    · induction hx₁ using Submodule.span_induction with
      | zero => rw [mul_zero]; exact zero_mem _
      | add _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
      | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
      | mem a ha =>
        obtain ⟨t, rfl | ⟨r, hr, rfl⟩⟩ := ha
        · rw [← mul_assoc, mul_sub, mul_one, heu, sub_self, zero_mul]
          exact zero_mem _
        · refine Submodule.mem_sup_right ?_
          rw [← mul_assoc]
          refine mul_mem_behindSpan (?_ : _ ∈ behindSpan P Lam μ g) _ _
          induction hr using Submodule.span_induction with
          | zero => rw [map_zero]; exact zero_mem _
          | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
          | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
          | mem a ha =>
            obtain ⟨r, z₀, r', hz₀, rfl⟩ := ha
            exact Submodule.subset_span ⟨_, _, _, not_isFront_insertBox w hz₀, by
              rw [map_mul, map_mul, ← he]⟩
    · refine Submodule.mem_sup_left ?_
      induction hx₂ using Submodule.span_induction with
      | zero => rw [mul_zero]; exact zero_mem _
      | add _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
      | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
      | mem a ha =>
        obtain ⟨a, b, w'', rfl⟩ := ha
        rw [he, he w' z']
        refine mul_mem_besideSpan (hom_mem_besideSpan _ _) (mul_mem_besideSpan (mul_mem_besideSpan
          (hom_mem_besideSpan _ _) (Submodule.subset_span
            ⟨1, Canon.KLR.e _ w.toSeq * b * Canon.KLR.e _ w''.toSeq, ?_⟩))
          (hom_mem_besideSpan _ _))
        rw [mul_one, (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq, ← mul_assoc, ← mul_assoc,
          redUnit_mul_toSeq, mul_assoc _ _ (redUnit _ _ _), toSeq_mul_redUnit]
  have := hstep _ hmem
  rwa [← mul_assoc, ← mul_assoc, heu] at this

end Span

end FurtherNotions.WebsterTrace

end
